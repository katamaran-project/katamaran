# PLAN-rsa.md Phase 5a: call br_i31_modpow_opt once, then leave the
# program at its fall-through end (_etext, defined by the linker).
	.text
	.globl	_start
_start:
	call	br_i31_modpow_opt
	j	_etext
