"""From the build directory, run python3 tests/riscv32-jal.py after
./configure --enable-cross && make riscv32-tcc. Requires GNU RISC-V binutils.
"""

import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

prefix = os.environ.get("CROSS_COMPILE", "riscv64-linux-gnu-")
tcc = Path("riscv32-tcc").resolve()


def check(directory, delta):
    # Force a relocation even though the target is relative to _start.
    source = f""".text
.globl _start
_start:
.word 0x000000ef
.reloc _start, R_RISCV_JAL, _start+({delta})
"""
    run([prefix + "as", "-march=rv32i", "-mabi=ilp32", "-o", "jal.o"],
        input=source, text=True, cwd=directory, check=True)
    result = run([tcc, "-Wl,-Ttext=0x200000", "-nostdlib", "-static",
                  "-o", "jal.out", "jal.o"], cwd=directory,
                 capture_output=True, text=True)
    if delta % 2 or not -1048576 <= delta <= 1048574:
        if result.returncode <= 0 or "R_RISCV_JAL relocation failed" not in result.stderr:
            return "expected a JAL range error, got " + (result.stderr or "success")
        return
    if result.returncode:
        return result.stderr.strip() or "link failed"
    run([prefix + "objcopy", "-O", "binary", "-j", ".text",
        "jal.out", "jal.bin"], cwd=directory, check=True)
    insn = int.from_bytes((directory / "jal.bin").read_bytes()[:4], "little")
    # J-type immediate fields in instruction order: 20, 10:1, 11, 19:12.
    offset = (insn & 0xff000) | ((insn >> 9) & 0x800) | ((insn >> 20) & 0x7fe)
    if insn & 0x80000000:
        offset -= 1 << 20
    if insn & 0xfff != 0xef or offset != delta:
        return f"got instruction {insn:#010x} with displacement {offset}"


cases = (-1048578, -1048576, -1048574, -4, -2, -1, 0, 1, 2, 4,
         1048574, 1048576, 1048578)
failures = 0
with TemporaryDirectory() as tmp:
    for delta in cases:
        error = check(Path(tmp), delta)
        if error:
            print(f"{delta}: {error}")
            failures += 1
print(f"R_RISCV_JAL: {failures} failures in {len(cases)} cases")
raise SystemExit(bool(failures))
