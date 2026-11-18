# PLAN-rsa.md Phase 4b: call br_i31_add once, then leave the program at its
# fall-through end (_etext, defined by the linker).
	.text
	.globl	_start
_start:
	call	br_i31_add
	j	_etext
