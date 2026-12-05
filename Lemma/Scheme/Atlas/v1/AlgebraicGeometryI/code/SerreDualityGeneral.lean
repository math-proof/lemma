module
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.RiemannRoch
open RiemannRoch


/--
[riemann_roch_line_bundle_p1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma main
  [Field k]
  {d : ℤ} :
-- imply
  (dimH0 k d : ℤ) - (dimH1 k d : ℤ) = d + 1 :=
-- proof
  riemann_roch_P1 (k := k) (d := d)

/--
[serre_duality_classical_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma serre_duality_classical_aux
  [Field k]
  {d : ℤ} :
-- imply
  (dimH0 k d : ℤ) - (dimH0 k (-2 - d) : ℤ) = d + 1 :=
-- proof
  riemann_roch_serre_form (k := k) (d := d)

/--
[genus_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma genus_aux
  [Field k] :
-- imply
  dimH1 k 0 = 0 :=
-- proof
  dimH1_nonneg (k := k) (m := 0)

/--
[arithmetic_eq_geometric_genus_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma arithmetic_eq_geometric_genus_aux
  [Field k] :
-- imply
  dimH1 k 0 = dimH0 k (-2) := by
-- proof
  have h0 : (0 : ℤ) = ↑(0 : ℕ) := rfl
  rw [h0, dimH1_nonneg (k := k) (m := 0), dimH0_neg (n := -2) (by norm_num)]

/--
[deg_canonical_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma deg_canonical_aux :
-- imply
  (-2 : ℤ) = 2 * 0 - 2 := by
-- proof
  ring

/--
[dimH0_ge_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma dim_h0_ge_aux
  [Field k]
  {d : ℤ} :
-- imply
  (dimH0 k d : ℤ) ≥ d + 1 - 0 := by
-- proof
  linarith [riemann_roch_P1 (k := k) (d := d),
    show (dimH1 k d : ℤ) ≥ 0 from Int.natCast_nonneg _]

/--
[cech_duality_dimension_P1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityGeneral.lean)
-/
@[path]
private lemma cech_duality_dimension_aux
  [Field k]
  {n : ℤ} :
-- imply
  dimH1 k n = dimH0 k (-2 - n) :=
-- proof
  serre_duality_P1 (k := k) (n := n)


-- created on 2026-10-23
-- updated on 2026-12-05
