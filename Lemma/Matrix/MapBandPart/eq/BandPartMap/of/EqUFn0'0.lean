import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
attribute generated:
- [path](?lemma=Matrix.MapBandPart.eq.BandPartMap.of.EqUFn0'0)
- [comm](?lemma=Matrix.BandPartMap.eq.MapBandPart.of.EqUFn0'0)
-/
@[path, comm]
private lemma main
  [Zero α]
  [Zero β]
  {f : α → β}
  {m n : ℕ}
-- given
  (hf : f 0 = 0)
  (X : α ^ (m × n))
  (l u d : ℕ) :
-- imply
  (X.band_part l u d).map f = (X.map f).band_part l u d := by
-- proof
  ext i j
  simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp [hf]


-- created on 2026-12-09
-- updated on 2026-12-25
