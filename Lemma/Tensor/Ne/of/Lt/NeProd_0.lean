import Lemma.Tensor.Lt.is.LtDataS
import Lemma.Vector.Ne.of.Lt.Ne_0
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Ne.of.Lt.NeProd_0)
- [comm 2](?lemma=Tensor.Ne.of.Gt.NeProd_0)
-/
@[path, comm 2]
private lemma main
  [Preorder α]
  {x y : Tensor α s}
-- given
  (h_s : s.prod ≠ 0)
  (h : x < y) :
-- imply
  x ≠ y := by
-- proof
  intro heq
  subst heq
  rw [Lt.is.LtDataS] at h
  exact Ne.of.Lt.Ne_0 h_s h rfl

@[path, comm 2]
private lemma ndarray
  [Preorder α]
  {x y : NDArray α s}
-- given
  (h_s : s.prod ≠ 0)
  (h : x < y) :
-- imply
  x ≠ y := by
-- proof
  intro heq
  subst heq
  rw [Lt.is.LtDataS.ndarray] at h
  let i : Fin s.prod := ⟨0, Nat.pos_of_ne_zero h_s⟩
  exact lt_irrefl (x.data i) (h i)


-- created on 2026-08-16
-- updated on 2026-12-13
