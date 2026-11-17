# picolibc 1.8.12's size-optimised RISC-V memset (machine/riscv/memset.S,
# -Os, rv32im), transcribed from the objdump in Example/Rsa/RsaMemset.v
# (msf_instrs) for linking; RsaModpowLink checks the linked copy against
# RsaMemset.memset_instrs by eq_refl.
	.text
	.globl	memset
	.type	memset,@function
memset:
	mv	a3, a0
	beqz	a2, .Ldone
.Lset:
	sb	a1, 0(a3)
	addi	a2, a2, -1
	addi	a3, a3, 1
	bnez	a2, .Lset
.Ldone:
	ret
