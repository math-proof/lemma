module
public import Def.v1.Atlas.NumberTheoryI.code.Def2371.Part2
@[expose] public section


section

variable (R : Type u) [Ring R] [Small.{v} R]

noncomputable instance ExtGroup_R.instAddCommGroup (M A : ModuleCat.{v} R) (n : ℕ) :
    AddCommGroup (ExtGroup_R R M A n) :=
  inferInstanceAs (AddCommGroup (ExtGroup M A n))

end
