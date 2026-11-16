# PLAN-rsa.md Phase 4e: call br_i31_to_monty once, then leave the
# program at its fall-through end (_etext, defined by the linker).
	.text
	.globl	_start
_start:
	call	br_i31_to_monty
	j	_etext
