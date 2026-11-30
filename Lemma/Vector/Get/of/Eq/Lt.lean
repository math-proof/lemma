import Lemma.Vector.Length.of.SEq
import Lemma.Vector.All_EqGetS.of.SEq
open Vector


@[path]
private lemma main
  {a b : List.Vector α n}
  {i : ℕ}
-- given
  (h_i : i < n)
  (h : a = b) :
-- imply
  a[i] = b[i] := by
-- proof
  rw [h]

@[path]
private lemma Fun
  {a b : Fin n → α}
  {i : Fin n}
-- given
  (h : a = b) :
-- imply
  a[i] = b[i] := by
-- proof
  rw [h]

@[path]
private lemma nat
  {v : List.Vector α n}
  {i j : ℕ}
-- given
  (h_i : i < n)
  (h : i = j) :
-- imply
  v[i] = v[j] := by
-- proof
  simp [h]

@[path]
private lemma Fun_nat
  {v : Fin n → α}
  {i j : Fin n}
-- given
  (h : i = j) :
-- imply
  v[i] = v[j] := by
-- proof
  simp [h]


-- created on 2025-07-06
-- updated on 2026-11-29
