import Lemma.Nat.GaloisRepIsIrreducibleRatFreyCurve.IsFreyTriple
import Lemma.Nat.NotGaloisRepIsIrreducibleRatFreyCurve.IsFreyTriple
open Nat


/--
Adapted from [FreyPackage.no_frey_package](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_no_frey_package.lean).
-/
@[path]
private lemma main
  {a b c : ℤ} {p : ℕ}
-- given
  (E : (p.freyCurve a b).IsElliptic) :
-- imply
  ¬ p.IsFreyTriple a b c := by
-- proof
  intro h
  exact NotGaloisRepIsIrreducibleRatFreyCurve.IsFreyTriple h
    (GaloisRepIsIrreducibleRatFreyCurve.IsFreyTriple h)


-- created on 2026-12-21
