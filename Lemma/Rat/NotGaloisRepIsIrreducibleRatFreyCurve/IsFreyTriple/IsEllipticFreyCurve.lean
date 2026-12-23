import Def.Nat.Prop.Int.Int.Int
import Def.Nat.WeierstrassCurveRat.Int.Int
import Initialize.Tactic.Attr.Basic
import Def.FLTPrelim_GaloisRep
open WeierstrassCurve.Affine.Point


/--
Pending proof of [FreyPackage.Wiles_Frey](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_no_frey_package.lean).
-/
@[path]
private lemma main
  {a b c : ℤ} {p : ℕ}
-- given
  (h : (p.freyCurve a b).IsElliptic)
  (h' : p.IsFreyTriple a b c) :
-- imply
  ¬ GaloisRepIsIrreducible (K := AlgebraicClosure ℚ) ℚ (p.freyCurve a b) p := by
-- proof
  let _ := h
  obtain ⟨ha, hb, hc, hp, hp5, heq, hab, ha4, hb2⟩ := h'
  sorry


-- created on 2026-12-21
-- updated on 2026-12-22
