import Lemma.Int.EqFmod.Any_Eq_Mul
import Lemma.Int.FmodAdd.eq.Fmod.EqFmod
open Int


@[path]
private lemma main
  {d q r : ℤ} :
-- imply
  (q * d + r).fmod d = r.fmod d := by
-- proof
  apply FmodAdd.eq.Fmod.EqFmod
  apply EqFmod.Any_Eq_Mul
  use q


-- created on 2025-03-30
