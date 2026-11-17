# picolibc 1.8.12's size-optimised RISC-V memcpy (machine/riscv/memcpy-asm.S,
# -Os, rv32im), transcribed from the objdump in Example/Rsa/RsaMemcpy.v
# (mcf_instrs) for linking; RsaModpowLink checks the linked copy against
# RsaMemcpy.memcpy_instrs by eq_refl.
	.text
	.globl	memcpy
	.type	memcpy,@function
memcpy:
	mv	a3, a0
	beqz	a2, .Ltmp0
.Ltmp1:
	lbu	a4, 0(a1)
	sb	a4, 0(a3)
	addi	a2, a2, -1
	addi	a3, a3, 1
	addi	a1, a1, 1
	bnez	a2, .Ltmp1
.Ltmp0:
	ret
