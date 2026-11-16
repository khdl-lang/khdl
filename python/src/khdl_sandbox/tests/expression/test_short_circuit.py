import pytest
from pathlib import Path

from khdl_sandbox.common.compare import compare_body
from khdl_sandbox.common.util import compile_custom, diag_error


@pytest.mark.parametrize("op", ["&&", "||"])
def test_short_circuit_compile_side_effect(op: str):
    for left in [False, True]:
        for right in [False, True]:
            if op == "&&":
                expected_side = left
                expected_result = left and right
            else:
                expected_side = not left
                expected_result = left or right

            src = f"""
            fn f() -> Tuple(bool, bool) {{
                var side = false;
                val result = {str(left).lower()} {op} {{ side = true; {str(right).lower()} }};
                return (side, result);
            }}
            """
            f = compile_custom(src).resolve("top.f")

            assert f() == (expected_side, expected_result)


@pytest.mark.parametrize("op", ["&&", "||"])
def test_short_circuit_hardware_side_effect(tmp_dir: Path, op: str):
    body = f"""
    var side = false;
    val result = a0 {op} {{ side = true; a1 }};
    return (side, result);
    """
    e = compare_body(["bool", "bool"], "Tuple(bool, bool)", body, tmp_dir)

    for left in [False, True]:
        for right in [False, True]:
            if op == "&&":
                expected_side = left
                expected_result = left and right
            else:
                expected_side = not left
                expected_result = left or right

            e.eval_assert([left, right], (expected_side, expected_result))


@pytest.mark.parametrize("op", ["&&", "||"])
@pytest.mark.parametrize("left", [False, True])
def test_short_circuit_mixed_side_effect(tmp_dir: Path, op: str, left: bool):
    body = f"""
    var side = false;
    val result = {str(left).lower()} {op} {{ side = true; a1 }};
    return (side, result);
    """
    e = compare_body(["bool", "bool"], "Tuple(bool, bool)", body, tmp_dir)

    for right in [False, True]:
        if op == "&&":
            expected_side = left
            expected_result = left and right
        else:
            expected_side = not left
            expected_result = left or right

        e.eval_assert([left, right], (expected_side, expected_result))


def test_short_circuit_implications():
    # the right side is evaluated knowing that the left side is true or false
    src = """
    module top ports(p: in async uint(0..8), arr: in async [4]bool, q: out async bool, r: out async bool) {
        comb {
            q = p < 4 && arr[p];
            r = p >= 4 || arr[p];
        }
    }
    """
    compile_custom(src).resolve("top.top")

    src = """
    module top ports(p: in async uint(0..8), arr: in async [4]bool, q: out async bool) {
        comb {
            q = p < 5 && arr[p];
        }
    }
    """
    with diag_error("array index out of bounds"):
        compile_custom(src).resolve("top.top")
