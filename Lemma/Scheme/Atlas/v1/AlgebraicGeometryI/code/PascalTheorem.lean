module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.PascalTheorem.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Polynomial PascalTheoremConics


/--
[natDegree_triple_linear_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {p₁ p₂ p₃ : Polynomial R}
-- given
  (h₀ : p₁.natDegree ≤ 1)
  (h₁ : p₂.natDegree ≤ 1)
  (h₂ : p₃.natDegree ≤ 1) :
-- imply
  3 ≥ (p₁ * p₂ * p₃).natDegree :=
-- proof
  calc
    _ ≤ (p₁ * p₂).natDegree + p₃.natDegree := natDegree_mul_le
    _ ≤ p₁.natDegree + p₂.natDegree + p₃.natDegree :=
      Nat.add_le_add_right natDegree_mul_le _
    _ ≤ 3 := Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂

/--
[eval_cubic_vanish](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma eval_cubic_vanish_path
  [Field k]
  {p r s q u v : Polynomial k}
  {t x : k}
-- given
  (h₀ : p.eval x = 0)
  (h₁ : q.eval x = 0) :
-- imply
  (p * r * s - Polynomial.C t * (q * u * v)).eval x = 0 := by
-- proof
  simp [eval_sub, eval_mul, eval_C, h₀, h₁]

/--
[eval_factor_vanish](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma eval_factor_vanish_path
  [Field k]
  {Q L : Polynomial k}
  {x : k}
-- given
  (h₀ : (Q * L).eval x = 0)
  (h₁ : Q.eval x ≠ 0) :
-- imply
  L.eval x = 0 := by
-- proof
  rw [eval_mul] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left h₁

/--
[monic_dvd_eq_mul_divByMonic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma monic_dvd_eq_mul_divByMonic_path
  [Field k]
  {f g : Polynomial k}
-- given
  (h₀ : g.Monic)
  (h : g ∣ f) :
-- imply
  f = g * Polynomial.divByMonic f g := by
-- proof
  obtain ⟨c, rfl⟩ := h
  rw [mul_divByMonic_cancel_left _ h₀]

/--
[InscribedHexagon.cubicP_deg_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma cubicP_deg_le_path
  [Field k]
  {c : ProjectiveConic k}
-- given
  (h : InscribedHexagon k c) :
-- imply
  h.cubicP.natDegree ≤ 3 := by
-- proof
  unfold InscribedHexagon.cubicP
  apply (natDegree_sub_le _ _).trans
    (max_le (main h.sideA_deg h.sideB_deg h.sideC_deg) _)
  calc
    _ ≤ (Polynomial.C h.t).natDegree + (h.oppA * h.oppB * h.oppC).natDegree :=
      natDegree_mul_le
    _ ≤ 0 + 3 := Nat.add_le_add (le_of_eq (natDegree_C h.t))
      (main h.oppA_deg h.oppB_deg h.oppC_deg)
    _ = 3 := by omega

/--
[pascal_divisibility](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_divisibility_path
  [Field k]
  {c : ProjectiveConic k}
-- given
  (h : InscribedHexagon k c) :
-- imply
  c.poly ∣ h.cubicP :=
-- proof
  c.irred.dvd_iff_not_isCoprime.mpr h.not_coprime

/--
[pascal_quotient_is_line](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_quotient_is_line_path
  [Field k]
  {c : ProjectiveConic k}
-- given
  (h : InscribedHexagon k c) :
-- imply
  h.pascalLine.natDegree ≤ 1 := by
-- proof
  unfold InscribedHexagon.pascalLine
  rw [Polynomial.natDegree_divByMonic _ c.monic, c.deg]
  have := cubicP_deg_le_path h
  omega

/--
[pascal_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_factorization_path
  [Field k]
  {c : ProjectiveConic k}
-- given
  (h : InscribedHexagon k c) :
-- imply
  h.cubicP = c.poly * h.pascalLine := by
-- proof
  unfold InscribedHexagon.pascalLine
  exact monic_dvd_eq_mul_divByMonic_path (f := h.cubicP) (g := c.poly)
    c.monic (pascal_divisibility_path h)

/--
[point_on_line_of_on_cubic_not_on_conic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma point_on_line_of_on_cubic_not_on_conic_path
  [Field k]
  {c : ProjectiveConic k}
  {x : k}
-- given
  (h : InscribedHexagon k c)
  (h₀ : h.cubicP.eval x = 0)
  (h₁ : c.poly.eval x ≠ 0) :
-- imply
  h.pascalLine.eval x = 0 := by
-- proof
  rw [pascal_factorization_path h] at h₀
  exact eval_factor_vanish_path (Q := c.poly) (L := h.pascalLine) (x := x) h₀ h₁

/--
[pascal_collinear_A](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_collinear_A_path
  [Field k]
  {c : ProjectiveConic k}
  {x : k}
-- given
  (h : InscribedHexagon k c)
  (h₀ : h.sideA.eval x = 0)
  (h₁ : h.oppA.eval x = 0)
  (h₂ : c.poly.eval x ≠ 0) :
-- imply
  h.pascalLine.eval x = 0 := by
-- proof
  apply point_on_line_of_on_cubic_not_on_conic_path h _ h₂
  exact eval_cubic_vanish_path h₀ h₁

/--
[pascal_collinear_B](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_collinear_B_path
  [Field k]
  {c : ProjectiveConic k}
  {x : k}
-- given
  (h : InscribedHexagon k c)
  (h₀ : h.sideB.eval x = 0)
  (h₁ : h.oppB.eval x = 0)
  (h₂ : c.poly.eval x ≠ 0) :
-- imply
  h.pascalLine.eval x = 0 := by
-- proof
  apply point_on_line_of_on_cubic_not_on_conic_path h _ h₂
  unfold InscribedHexagon.cubicP
  simp [eval_sub, eval_mul, eval_C, h₀, h₁]

/--
[pascal_collinear_C](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_collinear_C_path
  [Field k]
  {c : ProjectiveConic k}
  {x : k}
-- given
  (h : InscribedHexagon k c)
  (h₀ : h.sideC.eval x = 0)
  (h₁ : h.oppC.eval x = 0)
  (h₂ : c.poly.eval x ≠ 0) :
-- imply
  h.pascalLine.eval x = 0 := by
-- proof
  apply point_on_line_of_on_cubic_not_on_conic_path h _ h₂
  unfold InscribedHexagon.cubicP
  simp [eval_sub, eval_mul, eval_C, h₀, h₁]

/--
[pascal_theorem_conics](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean)
-/
@[path]
private lemma pascal_theorem_conics_path
  [Field k]
  {c : ProjectiveConic k}
  {x₀ x₁ x₂ : k}
-- given
  (h : InscribedHexagon k c)
  (h₀ : h.sideA.eval x₀ = 0)
  (h₁ : h.oppA.eval x₀ = 0)
  (h₂ : h.sideB.eval x₁ = 0)
  (h₃ : h.oppB.eval x₁ = 0)
  (h₄ : h.sideC.eval x₂ = 0)
  (h₅ : h.oppC.eval x₂ = 0)
  (h₆ : c.poly.eval x₀ ≠ 0)
  (h₇ : c.poly.eval x₁ ≠ 0)
  (h₈ : c.poly.eval x₂ ≠ 0) :
-- imply
  h.pascalLine.eval x₀ = 0 ∧ h.pascalLine.eval x₁ = 0 ∧ h.pascalLine.eval x₂ = 0 ∧ h.pascalLine.natDegree ≤ 1 :=
-- proof
  ⟨pascal_collinear_A_path h (x := x₀) h₀ h₁ h₆,
    pascal_collinear_B_path h (x := x₁) h₂ h₃ h₇,
    pascal_collinear_C_path h (x := x₂) h₄ h₅ h₈,
    pascal_quotient_is_line_path h⟩


public abbrev PascalTheoremConics.natDegree_triple_linear_le
  [CommRing R]
  {p₁ p₂ p₃ : Polynomial R}
-- given
  (h₁ : p₁.natDegree ≤ 1)
  (h₂ : p₂.natDegree ≤ 1)
  (h₃ : p₃.natDegree ≤ 1) :
-- imply
  (p₁ * p₂ * p₃).natDegree ≤ 3 :=
-- proof
  main h₁ h₂ h₃

public abbrev PascalTheoremConics.eval_cubic_vanish
  [Field k]
  {p r s q u v : Polynomial k}
  {t : k}
  {x : k}
-- given
  (hp : p.eval x = 0)
  (hq : q.eval x = 0) :
-- imply
  (p * r * s - Polynomial.C t * (q * u * v)).eval x = 0 :=
-- proof
  eval_cubic_vanish_path hp hq

public abbrev PascalTheoremConics.eval_factor_vanish
  [Field k]
  {Q L : Polynomial k}
  {x : k}
-- given
  (hP : (Q * L).eval x = 0)
  (hQ : Q.eval x ≠ 0) :
-- imply
  L.eval x = 0 :=
-- proof
  eval_factor_vanish_path hP hQ

public abbrev PascalTheoremConics.monic_dvd_eq_mul_divByMonic
  [Field k]
  {f g : Polynomial k}
-- given
  (hg : g.Monic)
  (h : g ∣ f) :
-- imply
  f = g * Polynomial.divByMonic f g :=
-- proof
  monic_dvd_eq_mul_divByMonic_path hg h

public abbrev PascalTheoremConics.InscribedHexagon.cubicP_deg_le
  [Field k]
  {conic : ProjectiveConic k}
-- given
  (hex : InscribedHexagon k conic) :
-- imply
  hex.cubicP.natDegree ≤ 3 :=
-- proof
  cubicP_deg_le_path hex

public abbrev PascalTheoremConics.pascal_divisibility
  [Field k]
  {conic : ProjectiveConic k}
-- given
  (hex : InscribedHexagon k conic) :
-- imply
  conic.poly ∣ hex.cubicP :=
-- proof
  pascal_divisibility_path hex

public abbrev PascalTheoremConics.pascal_quotient_is_line
  [Field k]
  {conic : ProjectiveConic k}
-- given
  (hex : InscribedHexagon k conic) :
-- imply
  hex.pascalLine.natDegree ≤ 1 :=
-- proof
  pascal_quotient_is_line_path hex

public abbrev PascalTheoremConics.pascal_factorization
  [Field k]
  {conic : ProjectiveConic k}
-- given
  (hex : InscribedHexagon k conic) :
-- imply
  hex.cubicP = conic.poly * hex.pascalLine :=
-- proof
  pascal_factorization_path hex

public abbrev PascalTheoremConics.point_on_line_of_on_cubic_not_on_conic
  [Field k]
  {conic : ProjectiveConic k}
  {x : k}
-- given
  (hex : InscribedHexagon k conic)
  (hP : hex.cubicP.eval x = 0)
  (hQ : conic.poly.eval x ≠ 0) :
-- imply
  hex.pascalLine.eval x = 0 :=
-- proof
  point_on_line_of_on_cubic_not_on_conic_path hex hP hQ

public abbrev PascalTheoremConics.pascal_collinear_A
  [Field k]
  {conic : ProjectiveConic k}
  {x : k}
-- given
  (hex : InscribedHexagon k conic)
  (h_sideA : hex.sideA.eval x = 0)
  (h_oppA : hex.oppA.eval x = 0)
  (h_not_on_conic : conic.poly.eval x ≠ 0) :
-- imply
  hex.pascalLine.eval x = 0 :=
-- proof
  pascal_collinear_A_path hex h_sideA h_oppA h_not_on_conic

public abbrev PascalTheoremConics.pascal_collinear_B
  [Field k]
  {conic : ProjectiveConic k}
  {x : k}
-- given
  (hex : InscribedHexagon k conic)
  (h_sideB : hex.sideB.eval x = 0)
  (h_oppB : hex.oppB.eval x = 0)
  (h_not_on_conic : conic.poly.eval x ≠ 0) :
-- imply
  hex.pascalLine.eval x = 0 :=
-- proof
  pascal_collinear_B_path hex h_sideB h_oppB h_not_on_conic

public abbrev PascalTheoremConics.pascal_collinear_C
  [Field k]
  {conic : ProjectiveConic k}
  {x : k}
-- given
  (hex : InscribedHexagon k conic)
  (h_sideC : hex.sideC.eval x = 0)
  (h_oppC : hex.oppC.eval x = 0)
  (h_not_on_conic : conic.poly.eval x ≠ 0) :
-- imply
  hex.pascalLine.eval x = 0 :=
-- proof
  pascal_collinear_C_path hex h_sideC h_oppC h_not_on_conic

public abbrev PascalTheoremConics.pascal_theorem_conics
  [Field k]
  {conic : ProjectiveConic k}
  {xA xB xC : k}
-- given
  (hex : InscribedHexagon k conic)
  (hA_side : hex.sideA.eval xA = 0)
  (hA_opp : hex.oppA.eval xA = 0)
  (hB_side : hex.sideB.eval xB = 0)
  (hB_opp : hex.oppB.eval xB = 0)
  (hC_side : hex.sideC.eval xC = 0)
  (hC_opp : hex.oppC.eval xC = 0)
  (hA_conic : conic.poly.eval xA ≠ 0)
  (hB_conic : conic.poly.eval xB ≠ 0)
  (hC_conic : conic.poly.eval xC ≠ 0) :
-- imply
  hex.pascalLine.eval xA = 0 ∧ hex.pascalLine.eval xB = 0 ∧ hex.pascalLine.eval xC = 0 ∧ hex.pascalLine.natDegree ≤ 1 :=
-- proof
  pascal_theorem_conics_path hex hA_side hA_opp hB_side hB_opp hC_side hC_opp
    hA_conic hB_conic hC_conic


-- created on 2026-10-23
-- updated on 2026-12-17
