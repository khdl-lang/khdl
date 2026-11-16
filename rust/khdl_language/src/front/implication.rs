use crate::front::compile::CompileRefs;
use crate::front::diagnostic::{DiagResult, Diagnostics};
use crate::front::domain::ValueDomain;
use crate::front::flow::ValueVersion;
use crate::front::types::{HardwareType, Type, TypeBool, Typed};
use crate::front::value::{HardwareValue, MaybeCompile, MixedCompoundValue, SimpleCompileValue, Value, ValueCommon};
use crate::mid::ir::{IrBoolBinaryOp, IrExpression, IrLargeArena};
use crate::syntax::pos::Span;
use crate::util::big_int::BigInt;
use crate::util::lattice::LatticeMerge;
use crate::util::range::RangeEmpty;
use crate::util::range_multi::{ClosedNonEmptyMultiRange, MultiRangeOps};
use fnv::FnvBuildHasher;
use indexmap::IndexMap;
use indexmap::map::Entry;
use std::fmt::Debug;

// TODO maybe optimize boolean self-implications, either with dedicated slot or SmallMap
#[derive(Debug, Clone)]
pub struct BoolImplications {
    if_true: ImplicationMap,
    if_false: ImplicationMap,
}

type ImplicationMap = IndexMap<ValueVersion, ImplicationKind, FnvBuildHasher>;

#[derive(Debug, Clone)]
pub struct Implication {
    pub version: ValueVersion,
    pub kind: ImplicationKind,
}

#[derive(Debug, Clone)]
pub enum ImplicationKind {
    BoolEq(bool),
    IntIn(ClosedNonEmptyMultiRange<BigInt>),
}

#[derive(Debug, Copy, Clone)]
pub enum ImplicationIntOp {
    Neq,
    Lt,
    Gt,
}

#[derive(Debug, Copy, Clone)]
pub struct Contradiction;

pub type ValueWithVersion<S = SimpleCompileValue, C = MixedCompoundValue, T = HardwareType, E = IrExpression> =
    Value<S, C, HardwareValueWithVersion<ValueVersion, T, E>>;
pub type ValueWithImplications<S = SimpleCompileValue, C = MixedCompoundValue, T = HardwareType, E = IrExpression> =
    Value<S, C, HardwareValueWithImplications<T, E>>;
pub type HardwareValueWithMaybeVersion = HardwareValueWithVersion<Option<ValueVersion>>;

#[derive(Debug, Clone)]
pub struct HardwareValueWithVersion<V = ValueVersion, T = HardwareType, E = IrExpression> {
    pub value: HardwareValue<T, E>,
    pub version: V,
}

#[derive(Debug, Clone)]
pub struct HardwareValueWithImplications<T = HardwareType, E = IrExpression, V = Option<ValueVersion>> {
    pub value: HardwareValue<T, E>,
    pub version: V,
    pub implications: BoolImplications,
}

impl<V> HardwareValueWithVersion<V> {
    pub fn map_version<F: FnOnce(V) -> U, U>(self, f: F) -> HardwareValueWithVersion<U> {
        HardwareValueWithVersion {
            value: self.value,
            version: f(self.version),
        }
    }
}

impl BoolImplications {
    pub const NONE: Self = BoolImplications {
        if_true: IndexMap::with_hasher(FnvBuildHasher::new()),
        if_false: IndexMap::with_hasher(FnvBuildHasher::new()),
    };

    pub fn push(&mut self, value: bool, implication: Implication) -> Result<(), Contradiction> {
        let slot = if value { &mut self.if_true } else { &mut self.if_false };
        branch_push(slot, implication)
    }

    pub fn push_bool_self(&mut self, diags: &Diagnostics, span: Span, version: ValueVersion) -> DiagResult {
        for b in [false, true] {
            self.push(b, Implication::new_bool(version, b))
                .map_err(|_: Contradiction| diags.report_error_internal(span, "bool self implication contradiction"))?;
        }
        Ok(())
    }

    #[allow(clippy::should_implement_trait)]
    pub fn not(self) -> Self {
        BoolImplications {
            if_true: self.if_false,
            if_false: self.if_true,
        }
    }

    pub fn binary(op: IrBoolBinaryOp, left: &Self, right: &Self) -> Result<Self, bool> {
        match op {
            IrBoolBinaryOp::And => left.and(right),
            IrBoolBinaryOp::Or => left.or(right),
            IrBoolBinaryOp::Xor => left.xor(right),
        }
    }

    pub fn and(&self, other: &Self) -> Result<Self, bool> {
        Ok(BoolImplications {
            if_true: branch_and(&self.if_true, &other.if_true).map_err(|_: Contradiction| false)?,
            if_false: branch_or(&self.if_false, &other.if_false),
        })
    }

    pub fn or(&self, other: &Self) -> Result<Self, bool> {
        Ok(BoolImplications {
            if_true: branch_or(&self.if_true, &other.if_true),
            if_false: branch_and(&self.if_false, &other.if_false).map_err(|_: Contradiction| true)?,
        })
    }

    pub fn xor(&self, other: &Self) -> Result<Self, bool> {
        fn branch_or_arms(
            a: Result<ImplicationMap, Contradiction>,
            b: Result<ImplicationMap, Contradiction>,
        ) -> Result<ImplicationMap, Contradiction> {
            match (a, b) {
                (Ok(a), Ok(b)) => Ok(branch_or(&a, &b)),
                (Ok(x), Err(Contradiction)) | (Err(Contradiction), Ok(x)) => Ok(x),
                (Err(Contradiction), Err(Contradiction)) => Err(Contradiction),
            }
        }

        let if_true = branch_or_arms(
            branch_and(&self.if_true, &other.if_false),
            branch_and(&self.if_false, &other.if_true),
        );
        let if_false = branch_or_arms(
            branch_and(&self.if_true, &other.if_true),
            branch_and(&self.if_false, &other.if_false),
        );

        match (if_true, if_false) {
            (Ok(if_true), Ok(if_false)) => Ok(BoolImplications { if_true, if_false }),
            (Ok(_), Err(Contradiction)) => Err(true),
            (Err(Contradiction), Ok(_)) => Err(false),
            _ => unreachable!(),
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        BoolImplications {
            if_true: branch_or(&self.if_true, &other.if_true),
            if_false: branch_or(&self.if_false, &other.if_false),
        }
    }

    pub fn get(&self, value: bool) -> impl Iterator<Item = Implication> {
        let slot = if value { &self.if_true } else { &self.if_false };
        slot.iter().map(|(&version, kind)| Implication {
            version,
            kind: kind.clone(),
        })
    }
}

fn branch_push(branch: &mut ImplicationMap, implication: Implication) -> Result<(), Contradiction> {
    let Implication { version, kind } = implication;

    match branch.entry(version) {
        Entry::Occupied(mut entry) => match (entry.get(), kind) {
            (&ImplicationKind::BoolEq(a), ImplicationKind::BoolEq(b)) => {
                if a == b {
                    Ok(())
                } else {
                    Err(Contradiction)
                }
            }
            (ImplicationKind::IntIn(a), ImplicationKind::IntIn(b)) => {
                let result = a.intersect(&b);
                match ClosedNonEmptyMultiRange::try_from(result) {
                    Ok(result) => {
                        entry.insert(ImplicationKind::IntIn(result));
                        Ok(())
                    }
                    Err(RangeEmpty) => Err(Contradiction),
                }
            }
            _ => Err(Contradiction),
        },
        Entry::Vacant(entry) => {
            entry.insert(kind);
            Ok(())
        }
    }
}

fn branch_and(a: &ImplicationMap, b: &ImplicationMap) -> Result<ImplicationMap, Contradiction> {
    let mut result = a.clone();
    for (&version, kind) in b {
        branch_push(
            &mut result,
            Implication {
                version,
                kind: kind.clone(),
            },
        )?;
    }
    Ok(result)
}

fn branch_or(a: &ImplicationMap, b: &ImplicationMap) -> ImplicationMap {
    a.iter()
        .filter_map(|(&version, a)| {
            b.get(&version).and_then(|b| {
                let kind = match (a, b) {
                    (&ImplicationKind::BoolEq(a), &ImplicationKind::BoolEq(b)) if a == b => ImplicationKind::BoolEq(a),
                    (ImplicationKind::IntIn(a), ImplicationKind::IntIn(b)) => ImplicationKind::IntIn(a.union(b)),
                    _ => return None,
                };
                Some((version, kind))
            })
        })
        .collect()
}

impl Implication {
    pub fn new_bool(value: ValueVersion, equal: bool) -> Self {
        Self {
            version: value,
            kind: ImplicationKind::BoolEq(equal),
        }
    }

    pub fn new_int(value: ValueVersion, range: ClosedNonEmptyMultiRange<BigInt>) -> Self {
        Self {
            version: value,
            kind: ImplicationKind::IntIn(range),
        }
    }
}

impl ImplicationKind {
    pub fn ty_hw(&self) -> HardwareType {
        match self {
            ImplicationKind::BoolEq(_) => HardwareType::Bool,
            ImplicationKind::IntIn(range) => HardwareType::Int(range.clone()),
        }
    }

    pub fn lattice_merge(self, other: ImplicationKind) -> LatticeMerge<ImplicationKind> {
        match (self, other) {
            (ImplicationKind::BoolEq(a), ImplicationKind::BoolEq(b)) => {
                if a == b {
                    LatticeMerge::Defined(ImplicationKind::BoolEq(a))
                } else {
                    LatticeMerge::Different
                }
            }
            (ImplicationKind::IntIn(a), ImplicationKind::IntIn(b)) => {
                LatticeMerge::Defined(ImplicationKind::IntIn(a.union(&b)))
            }
            _ => LatticeMerge::Different,
        }
    }
}

impl<S, C, T, E> ValueWithVersion<S, C, T, E> {
    pub fn into_value(self) -> Value<S, C, HardwareValue<T, E>> {
        self.map_hardware(|v| v.value)
    }
}

impl<S, C, T, E> ValueWithImplications<S, C, T, E> {
    pub fn simple(value: Value<S, C, HardwareValue<T, E>>) -> Self {
        value.map_hardware(HardwareValueWithImplications::simple)
    }

    pub fn into_value(self) -> Value<S, C, HardwareValue<T, E>> {
        self.map_hardware(|v| v.value)
    }
}

impl<T, E> HardwareValueWithImplications<T, E> {
    pub fn simple(value: HardwareValue<T, E>) -> Self {
        Self {
            value,
            version: None,
            implications: BoolImplications::NONE,
        }
    }
}

impl<T, E, V> HardwareValueWithImplications<T, E, V> {
    pub fn map_type<U>(self, f: impl FnOnce(T) -> U) -> HardwareValueWithImplications<U, E, V> {
        HardwareValueWithImplications {
            value: self.value.map_type(f),
            version: self.version,
            implications: self.implications,
        }
    }

    pub fn map_version<F: FnOnce(V) -> U, U>(self, f: F) -> HardwareValueWithImplications<T, E, U> {
        HardwareValueWithImplications {
            value: self.value,
            version: f(self.version),
            implications: self.implications,
        }
    }
}

impl<E> From<HardwareValueWithImplications<TypeBool, E>> for HardwareValueWithImplications<HardwareType, E> {
    fn from(value: HardwareValueWithImplications<TypeBool, E>) -> Self {
        value.map_type(|_: TypeBool| HardwareType::Bool)
    }
}

impl<C, E> From<MaybeCompile<bool, HardwareValueWithImplications<TypeBool, E>>>
    for ValueWithImplications<SimpleCompileValue, C, HardwareType, E>
{
    fn from(value: MaybeCompile<bool, HardwareValueWithImplications<TypeBool, E>>) -> Self {
        match value {
            MaybeCompile::Compile(v) => Value::Simple(SimpleCompileValue::Bool(v)),
            MaybeCompile::Hardware(v) => Value::Hardware(v.into()),
        }
    }
}

impl<V, E> Typed for HardwareValueWithVersion<V, HardwareType, E> {
    fn ty(&self) -> Type {
        self.value.ty.as_type()
    }
}

impl<E> Typed for HardwareValueWithImplications<HardwareType, E> {
    fn ty(&self) -> Type {
        self.value.ty.as_type()
    }
}

impl<V, E: Clone + Into<IrExpression>> ValueCommon for HardwareValueWithVersion<V, HardwareType, E> {
    fn domain(&self) -> ValueDomain {
        self.value.domain()
    }

    fn as_ir_expression_unchecked(
        &self,
        refs: CompileRefs,
        large: &mut IrLargeArena,
        span: Span,
        ty: &HardwareType,
    ) -> DiagResult<IrExpression> {
        self.value.as_ir_expression_unchecked(refs, large, span, ty)
    }
}

impl<E: Clone + Into<IrExpression>> ValueCommon for HardwareValueWithImplications<HardwareType, E> {
    fn domain(&self) -> ValueDomain {
        self.value.domain()
    }

    fn as_ir_expression_unchecked(
        &self,
        refs: CompileRefs,
        large: &mut IrLargeArena,
        span: Span,
        ty: &HardwareType,
    ) -> DiagResult<IrExpression> {
        self.value.as_ir_expression_unchecked(refs, large, span, ty)
    }
}
