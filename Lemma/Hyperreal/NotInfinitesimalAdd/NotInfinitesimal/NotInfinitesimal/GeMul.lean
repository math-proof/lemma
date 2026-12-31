import Lemma.Hyperreal.NotInfinitesimal.is.Any_GeAbs
import Lemma.Int.AbsAdd.eq.AddAbsS.GeMul
open Hyperreal Int


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h : a * b ≥ 0)
  (h_a : ¬a → 0)
  (h_b : ¬b → 0) :
-- imply
  ¬(a + b) → 0 := by
-- proof
  apply NotInfinitesimal.of.Any_GeAbs
  let ⟨⟨A, hA⟩, h_a⟩ := Any_GeAbs.of.NotInfinitesimal h_a
  let ⟨⟨B, hB⟩, h_b⟩ := Any_GeAbs.of.NotInfinitesimal h_b
  simp at h_a h_b
  use ⟨A + B, by linarith⟩
  simp
  calc
    _ ≤ |a| + |b| := by linarith
    _ = _ := (AbsAdd.eq.AddAbsS.GeMul h).symm


-- created on 2025-12-20
-- updated on 2027-01-01
