#!/usr/bin/env bash
# PLAN-rsa.md Phase 5a (D11): link br_i31_modpow_opt from per-caller COPIES of
# the proved function families, so every Phase 2-4 block is reused unchanged
# at its offset:
#
#   harness ++ modpow
#     ++ to_monty family   (tm ++ muladd_small ++ divrem ++ memmove ++ add ++ sub)
#     ++ montymul family   (mm ++ memset ++ sub)
#     ++ from_monty family (fm ++ sub)
#     ++ memcpy ++ br_ccopy
#
# br_i31_sub is the only function two families share; each family gets its own
# copy (symbol-renamed with llvm-objcopy, the caller's reference renamed to
# match), so each family's internal jal distances are the ones it was proved
# with.  modpow's direct muladd_small / memset calls land in the tm / mm
# families.  Paper caveat: a real linked binary, but not plain `ld`'s (that
# one would keep a single br_i31_sub).
#
# Inputs are committed: listings/hardened/*.s, spike/*.s (no BearSSL or
# picolibc checkout needed).
#
# Usage: link_modpow.sh <out dir>
#   writes <out>/modpow.elf and <out>/modpow_linked.dis; then
#   asm_to_ast.py --objdump --tables-aliases --name mpm <out>/modpow_linked.dis
set -euo pipefail

OUT=$(mkdir -p "$1" && cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
H=$HERE/listings/hardened
S=$HERE/spike
AS="clang --target=riscv32 -march=rv32im -mabi=ilp32 -c"
OBJCOPY=llvm-objcopy-18
OBJDUMP=llvm-objdump-18

asm() { $AS "$1" -o "$OUT/$2.o"; }

asm "$S/harness_modpow.s"     harness
asm "$H/i31_modpow2.s"        modpow
# to_monty family
asm "$H/i31_tmont.s"          tm
asm "$H/i31_muladd.s"         muladd
asm "$H/i32_div32.s"          divrem
asm "$S/memmove_picolibc.s"   memmove
asm "$H/i31_add.s"            add
asm "$H/i31_sub.s"            sub
# montymul family
asm "$H/i31_montmul.s"        mm
asm "$S/memset_picolibc.s"    memset
# from_monty family
asm "$H/i31_fmont.s"          fm
# leaves
asm "$S/memcpy_picolibc.s"    memcpy
asm "$H/ccopy.s"              ccopy

# one br_i31_sub per family: rename the definition copy and its caller's ref
for fam in tm mm fm; do
  $OBJCOPY --redefine-sym br_i31_sub=br_i31_sub_$fam "$OUT/sub.o" "$OUT/sub_$fam.o"
done
$OBJCOPY --redefine-sym br_i31_sub=br_i31_sub_tm "$OUT/muladd.o"
$OBJCOPY --redefine-sym br_i31_sub=br_i31_sub_mm "$OUT/mm.o"
$OBJCOPY --redefine-sym br_i31_sub=br_i31_sub_fm "$OUT/fm.o"

cd "$OUT"
ld.lld --relax -Ttext=0 -o modpow.elf \
  harness.o modpow.o \
  tm.o muladd.o divrem.o memmove.o add.o sub_tm.o \
  mm.o memset.o sub_mm.o \
  fm.o sub_fm.o \
  memcpy.o ccopy.o
$OBJDUMP -d --no-show-raw-insn modpow.elf > modpow_linked.dis
echo "linked $OUT/modpow.elf; listing $OUT/modpow_linked.dis"
