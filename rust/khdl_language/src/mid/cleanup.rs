use crate::mid::ir::{
    IrAssignmentTarget, IrBlock, IrClockedProcess, IrCombinatorialProcess, IrExpression, IrForStatement, IrIfStatement,
    IrLargeArena, IrModuleChild, IrModuleInfo, IrSignalOrVariable, IrStatement, IrString, IrStringPiece,
    IrStringSubstitution, IrVariable, IrVariables, ValueAccess,
};
use crate::mid::steps::{IrTargetStepScalar, IrTargetStepSlice, IrTargetSteps};
use crate::util::data::chain_keys;
use indexmap::{IndexMap, IndexSet};

// TODO also remove signal->var copies
pub fn cleanup_module(ir: &mut IrModuleInfo) {
    let IrModuleInfo {
        signals: _,
        large,
        children,
        debug_info_def_file: _,
        debug_info_id: _,
        debug_info_generic_args: _,
    } = ir;

    for child in children {
        match &mut child.inner {
            IrModuleChild::ClockedProcess(proc) => {
                let IrClockedProcess {
                    registers: _,
                    variables,
                    async_reset,
                    clock_signal: _,
                    clock_block,
                } = proc;

                // we don't need to worry about this, it is not allowed to access variables
                let _ = async_reset;

                cleanup_process(large, variables, clock_block);
            }
            IrModuleChild::CombinatorialProcess(proc) => {
                let IrCombinatorialProcess { variables, block } = proc;
                cleanup_process(large, variables, block);
            }
            IrModuleChild::ModuleInternalInstance(_) => {}
            IrModuleChild::ModuleExternalInstance(_) => {}
        }
    }
}

fn cleanup_process(large: &mut IrLargeArena, variables: &mut IrVariables, block: &mut IrBlock) {
    inline_vars_process(large, block);

    let mut used_vars = IndexSet::new();
    collect_used_vars_block(large, &mut used_vars, block);

    remove_dead_vars_block(block, &used_vars);
    variables.retain(|var, _| used_vars.contains(&var));
}

fn collect_used_vars_block(large: &IrLargeArena, used: &mut IndexSet<IrVariable>, block: &IrBlock) {
    block.visit_values_accessed(large, &mut |var, access| match access {
        ValueAccess::Read => {
            if let IrSignalOrVariable::Variable(var) = var {
                used.insert(var);
            }
        }
        ValueAccess::Write => {}
    });
}

fn remove_dead_vars_block(block: &mut IrBlock, used: &IndexSet<IrVariable>) {
    let IrBlock { statements } = block;
    statements.retain_mut(|stmt| match &mut stmt.inner {
        IrStatement::Assign(target, _source) => {
            let IrAssignmentTarget { base, steps: _ } = target;
            if let IrSignalOrVariable::Variable(base) = *base {
                used.contains(&base)
            } else {
                true
            }
        }
        IrStatement::Block(block) => {
            remove_dead_vars_block(block, used);
            !block.statements.is_empty()
        }
        IrStatement::If(IrIfStatement {
            condition: _,
            then_block,
            else_block,
        }) => {
            remove_dead_vars_block(then_block, used);
            if let Some(else_block) = else_block {
                remove_dead_vars_block(else_block, used);
            }
            true
        }
        IrStatement::For(IrForStatement {
            index: _,
            range: _,
            block,
        }) => {
            remove_dead_vars_block(block, used);
            true
        }
        IrStatement::Print(_) => true,
        IrStatement::AssertFailed => true,
    })
}

struct VarState<'p> {
    parent: Option<&'p VarState<'p>>,
    map: IndexMap<IrVariable, VarInfo>,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
struct VarInfo {
    version: u64,
    copy_of: Option<(IrVariable, u64)>,
}

fn inline_vars_process(large: &mut IrLargeArena, block: &mut IrBlock) {
    let mut next_version = Counter::new();
    let mut state = VarState::root();
    inline_vars_block(large, &mut state, &mut next_version, block);
}

fn inline_vars_block(large: &mut IrLargeArena, state: &mut VarState, next_version: &mut Counter, block: &mut IrBlock) {
    let IrBlock { statements } = block;

    statements.retain_mut(|stmt| {
        match &mut stmt.inner {
            IrStatement::Assign(IrAssignmentTarget { base, steps }, source) => {
                // visit expressions in steps
                let IrTargetSteps {
                    steps_scalar,
                    step_slice,
                } = steps;
                for step in steps_scalar {
                    match step {
                        IrTargetStepScalar::ArrayIndex(index) => inline_vars_expr(large, state, index),
                        IrTargetStepScalar::TupleIndex(index) | IrTargetStepScalar::StructField(index) => {
                            let _: usize = *index;
                        }
                    }
                }
                if let Some(step_slice) = step_slice {
                    let IrTargetStepSlice { start, len: _ } = step_slice;
                    inline_vars_expr(large, state, start);
                }

                // visit source expression
                inline_vars_expr(large, state, source);

                // skip useless assignments
                // TODO also count writes that are never read afterwards?
                let source_as_base = match *source {
                    IrExpression::Signal(s) => Some(IrSignalOrVariable::Signal(s)),
                    IrExpression::Variable(s) => Some(IrSignalOrVariable::Variable(s)),
                    _ => None,
                };
                if steps.is_empty() && source_as_base == Some(*base) {
                    // do not retain
                    return false;
                }

                // record assignment
                if let IrSignalOrVariable::Variable(base) = *base {
                    let copy_of = if steps.is_empty()
                        && let IrExpression::Variable(source) = *source
                    {
                        let source_info = state.var_info(source);
                        Some((source, source_info.version))
                    } else {
                        None
                    };

                    let version = next_version.next();
                    state.map.insert(base, VarInfo { version, copy_of });
                }
            }
            IrStatement::Block(block) => {
                inline_vars_block(large, state, next_version, block);
            }
            IrStatement::If(IrIfStatement {
                condition,
                then_block,
                else_block,
            }) => {
                inline_vars_expr(large, state, condition);

                let mut state_then = state.child();
                inline_vars_block(large, &mut state_then, next_version, then_block);

                let mut state_else = state.child();
                if let Some(else_block) = else_block {
                    inline_vars_block(large, &mut state_else, next_version, else_block);
                }

                state.join_branches(next_version, state_then.map, state_else.map);
            }
            IrStatement::For(_) => {
                // clobber all variables that are written, and don't bother doing any replacements
                // TODO we could still do inlining for variables that are not written in the loop itself
                stmt.inner
                    .visit_values_accessed(large, &mut |var, access| match access {
                        ValueAccess::Read => {}
                        ValueAccess::Write => {
                            if let IrSignalOrVariable::Variable(var) = var {
                                let version = next_version.next();
                                state.map.insert(var, VarInfo { version, copy_of: None });
                            }
                        }
                    });
            }
            IrStatement::Print(pieces) => inline_vars_string(large, state, pieces),
            IrStatement::AssertFailed => {}
        }

        // retain by default
        true
    })
}

fn inline_vars_string(large: &mut IrLargeArena, state: &VarState, s: &mut IrString) {
    for piece in s {
        match piece {
            IrStringPiece::Literal(_str) => {}
            IrStringPiece::Substitute(sub) => match sub {
                IrStringSubstitution::Integer(expr, _radix) => {
                    inline_vars_expr(large, state, expr);
                }
            },
        }
    }
}

fn inline_vars_expr(large: &mut IrLargeArena, state: &VarState, expr: &mut IrExpression) {
    let expr_new = expr.map_recursive(large, &mut |operand| {
        if let IrExpression::Variable(var) = *operand {
            let info = state.var_info(var);

            if let Some((other_var, other_version)) = info.copy_of {
                let other_info = state.var_info(other_var);
                if other_info.version == other_version {
                    return Some(IrExpression::Variable(other_var));
                }
            }
        }

        None
    });

    if let Some(new_expr) = expr_new {
        *expr = new_expr;
    }
}

impl VarState<'_> {
    fn root() -> Self {
        VarState {
            parent: None,
            map: Default::default(),
        }
    }

    fn child(&self) -> VarState<'_> {
        VarState {
            parent: Some(self),
            map: Default::default(),
        }
    }

    fn var_info(&self, var: IrVariable) -> VarInfo {
        let mut curr = self;
        loop {
            if let Some(&info) = curr.map.get(&var) {
                return info;
            }
            curr = match curr.parent {
                Some(parent) => parent,
                None => {
                    return VarInfo {
                        version: 0,
                        copy_of: None,
                    };
                }
            }
        }
    }

    fn join_branches(
        &mut self,
        next_version: &mut Counter,
        map_0: IndexMap<IrVariable, VarInfo>,
        map_1: IndexMap<IrVariable, VarInfo>,
    ) {
        let VarState { parent: _, map } = self;
        for &var in chain_keys(&map_0, &map_1) {
            let version = next_version.next();
            map.insert(var, VarInfo { version, copy_of: None });
        }
    }
}

struct Counter(u64);

impl Counter {
    fn new() -> Self {
        Counter(1)
    }

    fn next(&mut self) -> u64 {
        let val = self.0;
        self.0 += 1;
        val
    }
}
