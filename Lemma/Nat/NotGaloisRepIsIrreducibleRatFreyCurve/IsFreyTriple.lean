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
  {a b c : ℤ} {p : ℕ} [(Nat.freyCurve a b p).IsElliptic]
-- given
  (h : Nat.IsFreyTriple a b c p) :
-- imply
  ¬ GaloisRepIsIrreducible (K := AlgebraicClosure ℚ) ℚ (Nat.freyCurve a b p) p := by
-- proof
  obtain ⟨ha, hb, hc, hp, hp5, heq, hab, ha4, hb2⟩ := h
  sorry


-- created on 2026-12-21
