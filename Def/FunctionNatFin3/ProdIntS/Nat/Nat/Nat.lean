module
public import Def.Combinatorics.Words.TernaryAbelianCubeFreeLowerBound
@[expose] public section


noncomputable def Function.ac_pdiff (ω : ℕ → Fin 3) (i j k : ℕ) : ℤ × ℤ × ℤ :=
  ((MetaMathlibExt.ac_cnt ω 0 j k : ℤ) - (MetaMathlibExt.ac_cnt ω 0 i j : ℤ),
   (MetaMathlibExt.ac_cnt ω 1 j k : ℤ) - (MetaMathlibExt.ac_cnt ω 1 i j : ℤ),
   (MetaMathlibExt.ac_cnt ω 2 j k : ℤ) - (MetaMathlibExt.ac_cnt ω 2 i j : ℤ))
