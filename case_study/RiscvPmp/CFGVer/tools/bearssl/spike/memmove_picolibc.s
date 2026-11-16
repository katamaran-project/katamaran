# picolibc 1.8.12's size-optimised RISC-V memmove (machine/riscv/memmove.S,
# -Os, rv32im), transcribed from the objdump in Example/Rsa/RsaMemmove.v
# (mmf_instrs) for linking; RsaMuladd checks the linked copy against
# RsaMemmove.memmove_instrs by eq_refl.
	.text
	.globl	memmove
	.type	memmove,@function
memmove:
	beqz	a2, .Ldone
	mv	a4, a0
	li	a3, 1
	bltu	a0, a1, .Lcopy
	li	a3, -1
	add	a4, a4, a2
	add	a1, a1, a2
.Lincrement:
	add	a4, a4, a3
	add	a1, a1, a3
.Lcopy:
	lbu	a5, 0(a1)
	addi	a2, a2, -1
	sb	a5, 0(a4)
	bnez	a2, .Lincrement
.Ldone:
	ret
