module
public import Theorem.Analysis.Section_3_5.Part3
@[expose] public section


namespace Chapter3

noncomputable abbrev SetTheory.Set.fst [SetTheory] {X Y:Set} (z:X ×ˢ Y) : X :=
  ((mem_cartesian _ _ _).mp z.property).choose

noncomputable abbrev SetTheory.Set.snd [SetTheory] {X Y:Set} (z:X ×ˢ Y) : Y :=
  (exists_comm.mp ((mem_cartesian _ _ _).mp z.property)).choose

end Chapter3
