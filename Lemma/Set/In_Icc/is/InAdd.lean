import Lemma.Nat.LeAddS.is.Le
import Theorem.Data.Set.Sets
open Nat


/--
attribute generated:
- [path](?lemma=Set.In_Icc.is.InAdd)
- [comm](?lemma=Set.In_Icc.is.InAdd)
- [mp 8](?lemma=Set.In_Icc.is.InAdd)
- [mpr 4](?lemma=Set.In_Icc.is.InAdd)
-/
@[path, comm, mp 8, mpr 4]
private lemma main
  [Preorder α]
  [Add α]
  [AddRightMono α] [AddRightReflectLE α]
-- given
  (a b c x : α) :
-- imply
  x ∈ Icc a b ↔ x + c ∈ Icc (a + c) (b + c) := by
-- proof
  constructor
  <;> intros h
  <;> let ⟨h_ge, h_le⟩ := h
  <;> constructor
  repeat apply LeAddS.of.Le; assumption
  repeat apply Le.of.LeAddS; assumption


-- created on 2020-02-27
-- updated on 2026-10-26
