(* Example/Muladd/MuladdParamClose.v -- now a shim: the closers moved to
   CFGVer/VCClose.v (PLAN-cleanup-2 C1).  Kept for the *Result.v files. *)
From Katamaran Require Export RiscvPmp.CFGVer.VCClose.

(* The Result files cite these lemmas qualified (MuladdParamClose.X); they now
   live in Bitvector.v, so keep the old qualified names as abbreviations. *)
Notation sext_id32 := Katamaran.Bitvector.sext_id32.
Notation unsigned_land_ones := Katamaran.Bitvector.unsigned_land_ones.
Notation unsigned_shiftl_c := Katamaran.Bitvector.unsigned_shiftl_c.
Notation unsigned_shiftr_c := Katamaran.Bitvector.unsigned_shiftr_c.
Notation Z_ult := Katamaran.Bitvector.Z_ult.
