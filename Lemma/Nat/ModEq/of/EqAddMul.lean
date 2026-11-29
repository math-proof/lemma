import Lemma.Nat.Mod.of.EqAddMul
open Nat


/--
attribute generated:
- [path](?lemma=Nat.ModEq.of.EqAddMul)
- [comm 1](?lemma=Nat.ModEq.of.EqAddMul)
-/
@[path, comm 1]
private lemma main
  {n d q r : ℕ}
-- given
  (h : q * d + r = n) :
-- imply
  r ≡ n [MOD d] := by
-- proof
  simp [Nat.ModEq, Mod.of.EqAddMul h]


-- created on 2026-08-02
