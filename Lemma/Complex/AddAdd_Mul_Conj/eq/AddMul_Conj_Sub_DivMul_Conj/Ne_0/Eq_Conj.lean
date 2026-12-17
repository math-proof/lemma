import Notation.Analysis.Complex.Complexes
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a : ℝ}
  {z b b' c : ℂ}
-- given
  (h₀ : b' = ~b)
  (h₁ : a ≠ 0) :
-- imply
  a * z * ~z + b * z + b' * ~z + c = a * (z + ~b / a) * ~(z + ~b / a) + (c - b * ~b / a) := by
-- proof
  subst h₀
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast h₁
  simp only [Complex.conj, map_add, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  ring


-- created on 2023-05-02
-- updated on 2026-12-16
