import Lemma.Vector.Eq.of.Val
open Vector Bool Nat


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a.val = b.val) :
-- imply
  HEq a b := by
-- proof
  have h_length := Eq.Eq.UFn h (·.length)
  simp at h_length
  let b' : List.Vector α n := cast (by rw [h_length]) b
  have h_Eq : a.val = b'.val := by
    simp [b']
    rw [h]
    congr
    rw [h_length]
    grind
  have h_Eq := Eq.of.Val h_Eq
  simp_all
  simp [b']

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : List.ofFn a = List.ofFn b) :
-- imply
  HEq a b := by
-- proof
  have hn : n = m := by
    simpa [List.length_ofFn] using congrArg List.length h
  subst hn
  exact heq_of_eq (List.ofFn_injective h)


-- created on 2025-05-21
-- updated on 2026-11-30
