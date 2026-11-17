# PLAN-rsa.md Phase 4f: call br_i31_from_monty once, then leave the
# program at its fall-through end (_etext, defined by the linker).
	.text
	.globl	_start
_start:
	call	br_i31_from_monty
	j	_etext
