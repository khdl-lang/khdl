import itertools
import pytest
from pathlib import Path

from khdl_sandbox.common.compare import compare_body
from khdl_sandbox.common.util import compile_custom, diag_error


def test_signal_does_not_fit():
    src = """
    module top ports(p: in async uint(0..8)) {
        comb {
            var v: uint(0..4) = p;
        }
    }
    """
    c = compile_custom(src)

    with diag_error("type mismatch"):
        _ = c.resolve("top.top")


def test_signal_checked():
    src = """
    module top ports(p: in async uint(0..8)) {
        comb {
            if (p < 4) {
                var v: uint(0..4) = p;
            }
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_signal_reassigned():
    src = """
    module top ports(p: in async uint(0..8), q: in async uint(0..8)) {
        wire w;
        comb {
            w = p;
            if (w < 4) {
                w = q;
                var v: uint(0..4) = w;
            }
        }
    }
    """
    c = compile_custom(src)
    with diag_error("type mismatch"):
        _ = c.resolve("top.top")


def test_variable_does_not_fit():
    src = """
    module top ports(p: in async uint(0..8)) {
        comb {
            var s = p;
            var v: uint(0..4) = s;
        }
    }
    """
    c = compile_custom(src)

    with diag_error("type mismatch"):
        _ = c.resolve("top.top")


def test_variable_checked():
    src = """
    module top ports(p: in async uint(0..8)) {
        comb {
            var s = p;
            if (s < 4) {
                var v: uint(0..4) = s;
            }
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_variable_reassigned():
    src = """
    module top ports(p: in async uint(0..8), q: in async uint(0..8)) {
        comb {
            var s = p;
            if (s < 4) {
                s = q;
                var v: uint(0..4) = s;
            }
        }
    }
    """
    c = compile_custom(src)
    with diag_error("type mismatch"):
        _ = c.resolve("top.top")


def test_implied_type_int_const():
    ty = "0..8"

    check_unary_cond(ty, "p < 4", "0..4", "4..8")
    check_unary_cond(ty, "4 > p", "0..4", "4..8")

    check_unary_cond(ty, "p <= 4", "0..5", "5..8")
    check_unary_cond(ty, "4 >= p", "0..5", "5..8")

    check_unary_cond(ty, "p > 4", "5..8", "0..5")
    check_unary_cond(ty, "4 < p", "5..8", "0..5")

    check_unary_cond(ty, "p >= 4", "4..8", "0..4")
    check_unary_cond(ty, "4 <= p", "4..8", "0..4")

    check_unary_cond(ty, "p == 4", "4..5", "0..4, 5..8")
    check_unary_cond(ty, "4 == p", "4..5", "0..4, 5..8")

    check_unary_cond(ty, "p != 4", "0..4, 5..8", "4..5")
    check_unary_cond(ty, "4 != p", "0..4, 5..8", "4..5")


def test_implied_type_int_int():
    ty_a = "0..8"
    ty_b = "2..6"

    check_binary_cond(ty_a, ty_b, "a < b", "0..5", "2..8")
    check_binary_cond(ty_a, ty_b, "b > a", "0..5", "2..8")

    check_binary_cond(ty_a, ty_b, "a <= b", "0..6", "3..8")
    check_binary_cond(ty_a, ty_b, "b >= a", "0..6", "3..8")

    check_binary_cond(ty_a, ty_b, "a > b", "3..8", "0..6")
    check_binary_cond(ty_a, ty_b, "b < a", "3..8", "0..6")

    check_binary_cond(ty_a, ty_b, "a >= b", "2..8", "0..5")
    check_binary_cond(ty_a, ty_b, "b <= a", "2..8", "0..5")


def test_implied_type_operators():
    check_unary_cond("0..8", "2 <= p && p < 6", "2..6", "0..2, 6..8")
    check_unary_cond("0..8", "p < 2 || 6 <= p", "0..2, 6..8", "2..6")
    check_unary_cond("0..8", "2 <= p ^^ p < 6", "0..2, 6..8", "2..6")
    check_unary_cond("0..8", "!(2 <= p)", "0..2", "2..8")


def test_implied_contradiction_compare():
    # comparisons that are always true or false become compile-time constants
    check_unary_cond("0..8", "p < 0", None, "0..8")
    check_unary_cond("0..8", "p >= 8", None, "0..8")
    check_unary_cond("0..8", "p == 10", None, "0..8")
    check_unary_cond("0..8", "p != 10", "0..8", None)
    check_unary_cond("3..4", "p == 3", "3..4", None)
    check_unary_cond("3..4", "p < p", None, "3..4")


def test_implied_de_morgan():
    # both forms of de morgan's laws should result in the same implications
    ty_base = "0..8"
    cases = [
        # normal cases
        ("!(2 <= p && p < 6)", "!(2 <= p) || !(p < 6)", "0..2, 6..8", "2..6"),
        ("!(p < 2 || 6 <= p)", "!(p < 2) && !(6 <= p)", "2..6", "0..2, 6..8"),
        # contradictions, these become compile-time constants
        ("!(p < 2 && p > 5)", "!(p < 2) || !(p > 5)", "0..8", None),
        ("!(p < 6 || p > 1)", "!(p < 6) && !(p > 1)", None, "0..8"),
    ]
    for a, b, ty_true, ty_false in cases:
        check_unary_cond(ty_base, a, ty_true, ty_false)
        check_unary_cond(ty_base, b, ty_true, ty_false)


def test_implied_never_widens():
    # equality implies both values are in the intersection of both ranges, this should never widen the types,
    #   including when combined with other implications over multiple levels
    def case(ty_a: str, ty_b: str, conds: list[str], expected: tuple[str, str] | None):
        body = "const { print(type(a)); print(type(b)); }"
        for cond in reversed(conds):
            body = f"if ({cond}) {{ {body} }}"

        src = f"""
        module top ports(a: in async int({ty_a}), b: in async int({ty_b})) {{
            comb {{ {body} }}
        }}
        """
        c = compile_custom(src)
        with c.capture_prints() as cap:
            _ = c.resolve("top.top")
        assert cap.prints == ([] if expected is None else [f"int({t})\n" for t in expected])

    # single level
    case("0..4", "2..8", ["a == b"], ("2..4", "2..4"))
    case("0..4", "0..100", ["a == b"], ("0..4", "0..4"))
    case("0..100", "0..4", ["a == b"], ("0..4", "0..4"))
    case("0..4", "10..20", ["a == b"], None)

    # multiple levels, in both orders
    case("0..4", "2..8", ["a == b", "a < 3"], ("2..3", "2..4"))
    case("0..4", "2..8", ["a < 3", "a == b"], ("2..3", "2..3"))
    case("0..4", "0..100", ["a == b", "b >= 2", "a != 3"], ("0..3", "2..4"))


def check_unary_cond(ty: str, cond: str, ty_true: str | None, ty_false: str | None):
    src = f"""
    module top ports(p: in async int({ty})) {{
        comb {{
            const {{ print(type(p)); }}
            if ({cond}) {{
                val v = p;
                const {{ print("true: {{type(v)}}"); }}            
            }} else {{
                val v = p;
                const {{ print("false: {{type(v)}}"); }}
            }}
        }}
    }}
    """

    expected = [f"int({ty})\n"]
    if ty_true is not None:
        expected.append(f"true: int({ty_true})\n")
    if ty_false is not None:
        expected.append(f"false: int({ty_false})\n")

    c = compile_custom(src)
    with c.capture_prints() as cap:
        _ = c.resolve("top.top")
    assert cap.prints == expected


def check_binary_cond(ty_a: str, ty_b: str, cond: str, ty_true_a: str, ty_false_a: str):
    src = f"""
    module top ports(a: in async int({ty_a}), b: in async int({ty_b})) {{
        comb {{
            const {{ print(type(a)); print(type(b)); }}
            if ({cond}) {{
                val va = a;
                val vb = b;
                const {{ print(type(va)); print(type(vb)); }}
            }} else {{
                val va = a;
                val vb = b;
                const {{ print(type(va)); print(type(vb)); }}
            }}
        }}
    }}
    """

    c = compile_custom(src)
    with c.capture_prints() as cap:
        _ = c.resolve("top.top")
    assert cap.prints == [
        f"int({ty_a})\n", f"int({ty_b})\n",
        f"int({ty_true_a})\n", f"int({ty_b})\n",
        f"int({ty_false_a})\n", f"int({ty_b})\n"
    ]


@pytest.mark.parametrize("var", [False, True])
def test_bool_implies_itself(var: bool):
    t = "v" if var else "p"

    src = f"""
    module top ports(p: in async bool) {{
        comb {{
            val v = p;
            if ({t}) {{
                const {{ print("true"); }}
                if ({t}) {{
                    const {{ print("true.true"); }}
                }} else {{
                    const {{ print("true.false"); }}
                }}
            }} else {{
                const {{ print("false"); }}
                if ({t}) {{
                    const {{ print("false.true"); }}
                }} else {{
                    const {{ print("false.false"); }}
                }}
            }}
        }}
    }}
    """
    c = compile_custom(src)
    with c.capture_prints() as cap:
        _ = c.resolve("top.top")
    assert cap.prints == [
        "true\n",
        "true.true\n",
        "false\n",
        "false.false\n",
    ]


def test_imply_non_zero_div():
    src_raw = """
    module top ports(x: in async int(-4..=4), y: out async int(-4..=4)) {
        comb {
            y = 4 / x;
        }
    }
    """
    with diag_error("division by zero is not allowed"):
        _ = compile_custom(src_raw).resolve("top.top")

    src_checked = """
    module top ports(x: in async int(-4..=4), y: out async int(-4..=4)) {
        comb {
            if (x != 0) {
                y = 4 / x;
            } else {
                y = 0;
            }
        }
    }
    """
    _ = compile_custom(src_checked).resolve("top.top")


def test_imply_nested():
    src = """
    module top ports(p: in async uint(0..8)) {
        comb {
            if (p < 6) {
                if (p >= 2) {
                    var v: uint(2..6) = p;   
                }
            }
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_signal_bool_const():
    src = """
    module top ports(p: in async bool, q: out async bool) {
        comb {
            q = p;
            if (q) {
                q = false;
            }
            const { assert(!q); } 
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_var_bool_const():
    src = """
    module top ports(p: in async bool) {
        comb {
            var v = p;
            if (v) {
                v = false;
            }
            const { assert(!v); } 
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_signal_int_const():
    src = """
    module top ports(c: in async bool, q: out async uint(4)) {
        comb {
            if (c) {
                q = 5;
            } else {
                q = 5;
            }
            const { assert(q == 5); } 
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_var_int_const():
    src = """
    module top ports(c: in async bool) {
        comb {
            val v;
            if (c) {
                v = 5;
            } else {
                v = 5;
            }
            const { assert(v == 5); } 
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_signal_int_range():
    src = """
    module top ports(p: in async int(5), q: out async uint(4)) {
        wire w: int(5);
        comb {
            w = p;
            if (w < 0) {
                w = 0;
            }
            q = w; 
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_var_int_range():
    src = """
    module top ports(p: in async int(5), q: out async uint(4)) {
        comb {
            var v = p;
            if (v < 0) {
                v = 0;
            }
            q = v; 
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_merge_implication_var_int_range_kept_if(tmp_dir: Path):
    src = """
    var v = a0;
    if (a0 < 4) {
    } else {
        v = 0;
    }
    return v;
    """
    c = compare_body(["uint(8)"], "uint(2)", src, tmp_dir)
    c.eval_assert([3], 3)
    c.eval_assert([200], 0)


def test_merge_implication_signal_int_range_abs():
    src = """
    module top ports(p: in async int(-4..4)) {
        wire w: int(5);
        comb {
            if (p >= 0) {
                w = p;
            } else {
                w = -p;
            }
            val v = w;
            const { print(type(v)); }
        }
    }
    """
    c = compile_custom(src)
    with c.capture_prints() as cap:
        _ = c.resolve("top.top")
    assert cap.prints == ["int(0..5)\n"]


def test_merge_implication_var_int_range_abs():
    src = """
    module top ports(p: in async int(-4..4)) {
        comb {
            val v;
            if (p >= 0) {
                v = p;
            } else {
                v = -p;
            }
            const { print(type(v)); }
        }
    }
    """
    c = compile_custom(src)
    with c.capture_prints() as cap:
        _ = c.resolve("top.top")
    assert cap.prints == ["int(0..5)\n"]


def test_imply_assume():
    src = """
    module top ports(p: in async int(-4..4)) {
        comb {
            assert_assume(p >= 0);
            const { print(type(p)); }
        }
    }
    """
    c = compile_custom(src)
    with c.capture_prints() as cap:
        _ = c.resolve("top.top")
    assert cap.prints == ["int(0..4)\n"]


def test_imply_assume_contradiction():
    for body in ["assert_assume(p < 0);", "if (p < 2) { assert_assume(p > 5); }"]:
        src = f"""
        module top ports(p: in async uint(0..8)) {{
            comb {{ {body} }}
        }}
        """
        with diag_error("contradiction due to assume"):
            _ = compile_custom(src).resolve("top.top")


def test_imply_assignment_breaks_connection():
    """Test that assigning a new value to a variable breaks previous implications."""
    src = """
    module top ports(p: in async int(-4..4), q: in async int(-4..4)) {
        comb {
            var v = p;
            if (v < 0) {
                v = 0;
            }
            v = q;
            val _: uint = v;
        }
    }
    """
    c = compile_custom(src)
    with diag_error("type mismatch"):
        _ = c.resolve("top.top")


def test_imply_var_changed_type():
    """Test that assigning a variable a different type does not crash the compiler."""

    def case(new: str):
        src = f"""
        module top ports(p_int: in async int(-4..4), p_bool: in async bool) {{
            comb {{
                var v = p_int;
                val c = v >= 0;
                v = {new};
                if (c) {{
                    const {{ print("true"); }}
                }} else {{
                    const {{ print("false"); }}
                }}
            }}
        }}
        """
        c = compile_custom(src)
        with c.capture_prints() as cap:
            _ = c.resolve("top.top")
        assert cap.prints == ["true\n", "false\n"]

    case("p_bool")
    case("true")
    case("false")


def test_var_remembers_implications():
    src = """
    module top ports(p: in async int(-4..4), q: in async int(-4..4)) {
        comb {
            val c = p >= 0;
            if (c) {
                val _: uint = p;
            }
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_signal_remembers_implications():
    src = """
    module top ports(p: in async int(-4..4), q: in async int(-4..4)) {
        wire c: bool;
        comb {
            c = p >= 0;
            if (c) {
                val _: uint = p;
            }
        }
    }
    """
    c = compile_custom(src)
    _ = c.resolve("top.top")


def test_implication_through_alias():
    src = """
    module top ports(x: in async uint(0..8), y: out async uint(0..4)) {
        comb {
            val v = x;
            y = 0;
            if (x < 4) {
                y = v;
            }
            if (v < 4) {
                y = x;
            }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_contradiction_bool():
    src = """
    module top ports(p: in async bool) {
        comb {
            val c = !p;
            if (p) { if (c) { const { assert(false); } } }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_contradiction_int():
    src = """
    module top ports(a: in async uint(0..16)) {
        comb {
            val d = a < 8;
            if (a < 4) { if (d) {} else { const { assert(false); } } }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_signal_in_const():
    # bool inside condition should eval to constant
    src = """
    module top ports(p: in async bool) {
        comb {
            if (p) { const { assert(p); } } else { const { assert(!p); } }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_fold_stored_int():
    # contradicting condition inside condition should evaluate to false
    src = """
    module top ports(p: in async uint(0..8)) {
        comb {
            val c = p < 4;
            if (p >= 4) { const { assert(!c); } } else { const { assert(c); } }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_fold_stored_int_signal():
    src = """
    module top ports(p: in async uint(0..8)) {
        wire c: bool;
        comb {
            c = p < 4;
            if (p >= 4) { const { assert(!c); } } else { const { assert(c); } }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_fold_stored_bool():
    src = """
    module top ports(p: in async bool, q: in async bool) {
        comb {
            val c = p && q;
            if (!p) { const { assert(!c); } }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_short_circuit_implications_unreachable():
    # the left side folds to a constant, so the right side is not evaluated at all
    src = """
    module top ports(p: in async uint(0..8), arr: in async [4]bool, q: out async bool) {
        comb {
            val c = p < 4;
            q = false;
            if (p >= 4) {
                q = c && arr[p];
            }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_short_circuit_implications_right_const():
    # the right side is a compile-time constant in the branch where it is evaluated
    check_unary_cond("0..8", "p < 4 && p < 6", "0..4", "4..8")
    check_unary_cond("0..8", "p < 4 || p < 2", "0..4", "4..8")


def test_function_return_implications():
    src = """
    fn small(x: uint(0..8)) -> bool {
        return x < 4;
    }
    fn wrap(x: uint(0..8)) -> bool {
        val r = small(x);
        return r;
    }
    module top ports(p: in async uint(0..8)) {
        comb {
            if (small(p)) {
                val v: uint(0..4) = p;
            }
            if (!wrap(p)) {
                val v: uint(4..8) = p;
            }
        }
    }
    """
    compile_custom(src).resolve("top.top")


def test_implied_xor():
    check_unary_cond("0..8", "(p < 4) ^^ (p < 2)", "2..4", "0..2, 4..8")
    check_unary_cond("0..8", "(p < 4) ^ (p < 2)", "2..4", "0..2, 4..8")
    check_unary_cond("0..8", "!((p < 4) ^^ (p < 2))", "0..2, 4..8", "2..4")
    # contradictions, these become compile-time constants
    check_unary_cond("0..8", "(p < 4) ^^ (p < 4)", None, "0..8")
    check_unary_cond("0..8", "(p < 4) ^^ (p >= 4)", "0..8", None)


def test_implied_bool_eq():
    check_unary_cond("0..8", "(p < 4) != (p < 2)", "2..4", "0..2, 4..8")
    check_unary_cond("0..8", "(p < 4) == (p < 2)", "0..2, 4..8", "2..4")
    # contradictions, these become compile-time constants
    check_unary_cond("0..8", "(p < 4) == (p < 4)", "0..8", None)
    check_unary_cond("0..8", "(p < 4) != (p < 4)", None, "0..8")
    check_unary_cond("0..8", "(p < 4) == (p >= 4)", None, "0..8")
