# PLAN-rsa.md Phase 4a: call br_divrem once, then leave the program
# at its fall-through end (_etext, defined by the linker).
	.text
	.globl	_start
_start:
	call	br_divrem
	j	_etext
