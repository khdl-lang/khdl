import shutil
from pathlib import Path

import khdl
import pytest

from khdl_sandbox.common.util import compile_custom


def test_verilator_creates_build_dir(tmp_dir: Path):
    build_dir = tmp_dir / "does" / "not" / "exist"
    assert not build_dir.exists()

    src = "module top ports(y: out async bool) { comb { y = true; } }"
    inst = compile_custom(src).resolve("top.top").as_verilated(build_dir).instance()
    inst.init()
    inst.step(1)
    assert inst.ports.y is True


def test_verilator_rebuild_same_dir(tmp_dir: Path):
    src_pass = "module top ports(x: in async bool, y: out async bool) { comb { y = x; } }"""
    src_inv = "module top ports(x: in async bool, y: out async bool) { comb { y = !x; } }"""

    inst_pass = compile_custom(src_pass).resolve("top.top").as_verilated(tmp_dir).instance()
    inst_inv = compile_custom(src_inv).resolve("top.top").as_verilated(tmp_dir).instance()
    inst_pass.init()
    inst_inv.init()

    def check(inst: khdl.VerilatedInstance, x: bool, y: bool):
        inst.ports.x = x
        inst.step(1)
        assert inst.ports.y is y

    check(inst_pass, False, False)
    check(inst_pass, True, True)
    check(inst_inv, False, True)
    check(inst_inv, True, False)


def test_verilator_rebuild_with_stale_objects(tmp_dir: Path):
    src = "module top ports(x: in async bool, y: out async bool) { comb { y = x; } }"
    top: khdl.Module = compile_custom(src).resolve("top.top")
    top.as_verilated(tmp_dir)

    # simulate an object file left behind by an earlier build with different generated sources
    obj_dir = tmp_dir / "obj_dir"
    obj = next(obj_dir.glob("VTop*.o"))
    shutil.copyfile(obj, obj_dir / "obsolete.o")

    inst = top.as_verilated(tmp_dir).instance()
    inst.ports.x = True
    inst.init()
    inst.step(1)
    assert inst.ports.y is True


def test_verilator_constant_comparison(tmp_dir: Path):
    src = "module top ports(x: in async uint(2), y: out async bool) { comb { val low = x & 3; y = low <= 3; } }"
    inst = compile_custom(src).resolve("top.top").as_verilated(tmp_dir).instance()
    inst.init()
    for x in range(4):
        inst.ports.x = x
        inst.step(1)
        assert inst.ports.y is True


def test_verilator_init_required(tmp_dir: Path):
    src = "module top ports(x: in async bool, y: out async bool) { comb { y = x; } }"
    inst = compile_custom(src).resolve("top.top").as_verilated(tmp_dir).instance()

    # inputs can be set before initialization, but nothing can be evaluated or read yet
    inst.ports.x = True
    with pytest.raises(khdl.VerilationException, match="Cannot step before the instance has been initialized"):
        inst.step(1)
    with pytest.raises(khdl.VerilationException, match="Cannot read a port before the instance has been initialized"):
        _ = inst.ports.y

    # init evaluates the initial input values
    inst.init()
    assert inst.ports.y is True

    # init can only be called once
    with pytest.raises(khdl.VerilationException, match="already been initialized"):
        inst.init()


# the register stores the input on every rising clock edge
_SRC_EDGE = """
module top ports(clk: in clock, x: in sync(clk) uint(8), y: out sync(clk) uint(8)) {
    clocked(clk) {
        reg wire y = undef;
        y = x;
    }
}
"""


def test_verilator_init_first_rising_edge(tmp_dir: Path):
    inst = compile_custom(_SRC_EDGE).resolve("top.top").as_verilated(tmp_dir).instance()
    ports = inst.ports

    # initialized with a low clock, so the first rising edge is detected
    ports.clk = False
    ports.x = 5
    inst.init()
    ports.clk = True
    inst.step(1)
    assert ports.y == 5


def test_verilator_init_high_clock_is_not_an_edge(tmp_dir: Path):
    inst = compile_custom(_SRC_EDGE).resolve("top.top").as_verilated(tmp_dir).instance()
    ports = inst.ports

    # initialization with a high clock does not count as a rising edge
    ports.clk = True
    ports.x = 5
    inst.init()
    ports.x = 6
    inst.step(1)
    ports.clk = False
    inst.step(1)
    assert ports.y != 5

    ports.clk = True
    inst.step(1)
    assert ports.y == 6


def test_verilator_init_traces_time_zero(tmp_dir: Path):
    src = "module top ports(x: in async bool, y: out async bool) { comb { y = x; } }"
    trace_path = tmp_dir / "trace.vcd"
    inst = compile_custom(src).resolve("top.top").as_verilated(tmp_dir, trace=True).instance(str(trace_path))
    inst.ports.x = True
    inst.init()
    inst.step(1)
    inst.save_trace()

    timestamps = [line for line in trace_path.read_text().splitlines() if line.startswith("#")]
    assert timestamps == ["#0", "#1"]
