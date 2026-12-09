from pathlib import Path

from khdl_sandbox.common.util import compile_custom, diag_error


def test_reg_simple():
    src = """
    module top ports(clk: in clock, rst: in async bool, y: out sync(clk, async rst) bool) {
        wire w: uint(8);
        clocked(clk, async rst) {
            reg wire y = false;
            reg wire w = 5;
            reg r = true;
            
            y = !y;
            w = 0;
            r = r ^ y;
        }
    }
    """
    _ = compile_custom(src).resolve("top.top")


def test_reg_port_simple():
    src = """
    module top ports(clk: in clock, rst: in async bool, y: out sync(clk, async rst) bool) {
        clocked(clk, async rst) {
            reg wire y = false;
            y = !y;
        }
    }
    """
    _ = compile_custom(src).resolve("top.top")


def test_non_reg_clocked():
    src = """
    module top ports(clk: in clock, rst: in async bool, y: out sync(clk, async rst) bool) {
        clocked(clk, async rst) {
            y = !y;
        }
    }
    """
    with diag_error("clocked process cannot drive port without marking it as a register"):
        _ = compile_custom(src).resolve("top.top")


def test_reg_twice():
    src = """
    module top ports(clk: in clock, rst: in async bool, y: out sync(clk, async rst) bool) {
        clocked(clk, async rst) {
            reg wire y = false;
            reg wire y = false;
            y = !y;
        }
    }
    """
    with diag_error("port already marked as a register in this process"):
        _ = compile_custom(src).resolve("top.top")


def test_reg_domain_different():
    src = """
    // different domain, but valid: output domain is less strict
    module top_valid ports(clk: in clock, rst: in async bool, y: out async bool) {
        clocked(clk, async rst) {
            reg wire y = false;
        }
    }
    
    // different domain, invalid: output domain is more strict
    module top_invalid ports(clk: in clock, rst: in async bool, y: out sync(clk) bool) {
        clocked(clk, async rst) {
            reg wire y = false;
        }
    }
    """
    _ = compile_custom(src).resolve("top.top_valid")
    with diag_error("invalid domain crossing: different reset"):
        _ = compile_custom(src).resolve("top.top_invalid")


def test_reg_decl_in_function(tmp_dir: Path):
    src = """
    module top ports(
        clk: in clock,
        rst: in async bool,
        sync(clk, async rst) {
            x: in int(8),
            y1: out int(8),
            y2: out int(8),
            y3: out int(8),
        }
    ) {
        clocked(clk, async rst) {
            reg wire y1 = -1;
            reg wire y2 = -1;
            reg wire y3 = -1;
        
            y1 = x;
            y2 = delay(int(8), x, -1);
            y3 = delay(int(8), delay(int(8), x, -1), -1);
        }
    }
    
    fn delay(T: type, next: T, reset: T) -> T {
        reg d: T = reset;
        val v = d;
        d = next;
        return v;
    }
    """
    top = compile_custom(src).resolve("top.top")

    print(top.as_verilog().source)
    inst = top.as_verilated(tmp_dir).instance()

    ports = inst.ports

    ports.rst = False
    inst.init()
    inst.step(1)
    ports.rst = True
    inst.step(1)
    ports.rst = False
    inst.step(1)

    values = range(4)
    for i in values:
        ports.x = i

        ports.clk = True
        inst.step(1)
        ports.clk = False
        inst.step(1)

        expected = ([-1] * 2 + list(values))[i:i + 3]
        actual = [ports.y3, ports.y2, ports.y1]
        assert expected == actual


def test_reg_input_port():
    src = """
    module top ports(
        clk: in clock,
        x: in sync(clk) uint(8),
    ) {
        clocked(clk) {
            reg wire x = undef;    
        }
    }
    """
    with diag_error("cannot drive an input port with a register"):
        _ = compile_custom(src).resolve("top.top")


def test_reg_interface_port():
    src = """
    interface Data { x: uint(8), view Output { x: out } }
    module top ports (
        clk: in clock,
        data: interface sync(clk) Data.Output,
    ) {
        clocked(clk) {
            reg wire data.x = undef;
            data.x = 4;
        }
    }
    """
    _ = compile_custom(src).resolve("top.top")


def test_reg_decl_deref():
    src = """
    module top ports (
        clk: in clock,
        data: out sync(clk) uint(8),
    ) {
        clocked(clk) {
            val v = ref(data);
            reg wire deref(v) = undef;
            data = 5;
        }
    }
    """
    _ = compile_custom(src).resolve("top.top")
