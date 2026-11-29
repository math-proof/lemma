import Lemma.Int.EqToNat.of.Ge_0
import Lemma.Int.EqToNat_0.of.Lt_0
import Lemma.Int.LeToNat.is.Le
import Lemma.Nat.LtCoeS.is.Lt
import Lemma.Nat.NotLt.of.Ge
import Lemma.Nat.NotLe.is.Gt
import Lemma.Set.In_Ico.is.Le.Lt
open Int Set Nat


/--
attribute generated:
- [path](?lemma=Int.In_Ico.is.In_IcoToNatS)
- [comm](?lemma=Int.In_Ico.is.In_IcoToNatS)
- [mp](?lemma=Int.In_Ico.is.In_IcoToNatS)
- [mpr](?lemma=Int.In_Ico.is.In_IcoToNatS)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x : ℕ)
  (a b : ℤ) :
-- imply
  ↑x ∈ Ico a b ↔ x ∈ Ico a.toNat b.toNat := by
-- proof
  grind


-- created on 2026-08-08
