# PLAN-rsa.md Phase 4c: call br_i31_muladd_small once, then leave the
# program at its fall-through end (_etext, defined by the linker).
	.text
	.globl	_start
_start:
	call	br_i31_muladd_small
	j	_etext
