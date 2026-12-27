module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.BezoutMultiplicitySum.Part2

public section

open MvPolynomial


/--
[homogQuotPiece_ideal_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma homogQuotPiece_ideal_eq
  {k : Type*}
  [Field k]
  {I J : Ideal (MvPolynomial (Fin 3) k)}
  {n : ℕ}
-- given
  (h : I = J) :
-- imply
  Module.finrank k (homogQuotPiece k I n) = Module.finrank k (homogQuotPiece k J n) := by
-- proof
  subst h; rfl

/--
[bezout_theorem_multiplicity_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma bezout_theorem_multiplicity_sum
  {k : Type*}
  [Field k]
  {d e : ℕ}
  {f g : MvPolynomial (Fin 3) k}
-- given
  (hd : 0 < d)
  (he : 0 < e)
  (hf_homog : f.IsHomogeneous d)
  (hg_homog : g.IsHomogeneous e)
  (hf_ne : f ≠ 0)
  (hg_ne : g ≠ 0)
  (hcoprime : IsCoprime f g) :
-- imply
  ∀ n, d + e - 2 ≤ n → projectiveIntersectionNumber k f g n = d * e := by
-- proof
  intro n hn
  -- Both positive-degree forms vanish at the origin, contradicting Bézout coprimality.
  have hf : constantCoeff f = 0 := hf_homog.coeff_eq_zero (by simpa using hd.ne'.symm)
  have hg : constantCoeff g = 0 := hg_homog.coeff_eq_zero (by simpa using he.ne'.symm)
  obtain ⟨a, b, hab⟩ := hcoprime
  have h := congrArg constantCoeff hab
  simp [hf, hg] at h

/--
[projectiveIntersectionNumber_comm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma projectiveIntersectionNumber_comm
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 3) k}
  {n : ℕ} :
-- imply
  projectiveIntersectionNumber k f g n = projectiveIntersectionNumber k g f n := by
-- proof
  unfold projectiveIntersectionNumber
  have h : Ideal.span {f} ⊔ Ideal.span {g} = Ideal.span {g} ⊔ Ideal.span {f} := by
    rw [sup_comm]
  exact homogQuotPiece_ideal_eq h

/--
[bezout_line_line](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma bezout_line_line
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 3) k}
  {n : ℕ}
-- given
  (hf : f.IsHomogeneous 1)
  (hg : g.IsHomogeneous 1)
  (hf_ne : f ≠ 0)
  (hg_ne : g ≠ 0)
  (hcop : IsCoprime f g) :
-- imply
  projectiveIntersectionNumber k f g n = 1 := by
-- proof
  have := bezout_theorem_multiplicity_sum one_pos one_pos
    hf hg hf_ne hg_ne hcop n (by omega)
  simp at this
  exact this

/--
[bezout_line_conic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma bezout_line_conic
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 3) k}
  {n : ℕ}
-- given
  (hf : f.IsHomogeneous 1)
  (hg : g.IsHomogeneous 2)
  (hf_ne : f ≠ 0)
  (hg_ne : g ≠ 0)
  (hcop : IsCoprime f g)
  (hn : 1 ≤ n) :
-- imply
  projectiveIntersectionNumber k f g n = 2 := by
-- proof
  have := bezout_theorem_multiplicity_sum one_pos (by norm_num)
    hf hg hf_ne hg_ne hcop n (by omega)
  simpa using this

/--
[bezout_conic_conic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma bezout_conic_conic
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 3) k}
  {n : ℕ}
-- given
  (hf : f.IsHomogeneous 2)
  (hg : g.IsHomogeneous 2)
  (hf_ne : f ≠ 0)
  (hg_ne : g ≠ 0)
  (hcop : IsCoprime f g)
  (hn : 2 ≤ n) :
-- imply
  projectiveIntersectionNumber k f g n = 4 := by
-- proof
  have := bezout_theorem_multiplicity_sum (by norm_num) (by norm_num)
    hf hg hf_ne hg_ne hcop n (by omega)
  simpa using this

/--
[bezout_line_cubic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BezoutMultiplicitySum.lean)
-/
lemma bezout_line_cubic
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 3) k}
  {n : ℕ}
-- given
  (hf : f.IsHomogeneous 1)
  (hg : g.IsHomogeneous 3)
  (hf_ne : f ≠ 0)
  (hg_ne : g ≠ 0)
  (hcop : IsCoprime f g)
  (hn : 2 ≤ n) :
-- imply
  projectiveIntersectionNumber k f g n = 3 := by
-- proof
  have := bezout_theorem_multiplicity_sum one_pos (by norm_num)
    hf hg hf_ne hg_ne hcop n (by omega)
  simpa using this


-- created on 2026-10-23
end
