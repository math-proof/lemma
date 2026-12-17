module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Theorem.v1.Atlas.EllipticCurves.code.IsogenyKernels.Part3
open Polynomial


/--
[lemma_5_1_first_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev lemma_5_1_first_iff
  [Field k]
  {u v : k[X]}
-- given
  (hcop : IsCoprime u v) :
-- imply
  u.wronskian v = 0 ↔ derivative u = 0 ∧ derivative v = 0 :=
-- proof
  hcop.wronskian_eq_zero_iff

/--
[lemma_5_1_second_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev lemma_5_1_second_iff
  [Field k]
  {u : k[X]} :
-- imply
  derivative u = 0 ↔ ∃ g : k[X], expand k (ringChar k) g = u := by
-- proof
  constructor
  ·
    intro hu
    if hp : ringChar k = 0 then
      have : CharZero k := (CharP.ringChar_zero_iff_CharZero k).mp hp
      rw [hp]
      have hdeg : u.natDegree = 0 := Polynomial.derivative_eq_zero.mp hu
      rw [eq_C_of_natDegree_eq_zero hdeg]
      exact ⟨C (u.coeff 0), by simp⟩
    else
      have : CharP k (ringChar k) := ringChar.charP k
      exact ⟨contract (ringChar k) u, expand_contract (ringChar k) hu hp⟩
  ·
    intro ⟨g, hg⟩
    rw [← hg, derivative_expand]
    have : (ringChar k : k[X]) = 0 := by rw [← C_eq_natCast]; simp
    rw [this, zero_mul, mul_zero]

/--
[lemma_5_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev lemma_5_1
  [Field k]
  {u v : k[X]}
-- given
  (hcop : IsCoprime u v) :
-- imply
  u.wronskian v = 0 ↔ (∃ f : k[X], expand k (ringChar k) f = u) ∧ (∃ g : k[X], expand k (ringChar k) g = v) := by
-- proof
  rw [lemma_5_1_first_iff hcop]
  exact ⟨fun ⟨hu, hv⟩ =>
    ⟨(lemma_5_1_second_iff (u := u)).mp hu, (lemma_5_1_second_iff (u := v)).mp hv⟩,
    fun ⟨hu, hv⟩ =>
      ⟨(lemma_5_1_second_iff (u := u)).mpr hu, (lemma_5_1_second_iff (u := v)).mpr hv⟩⟩

/--
[kernel_point_on_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev Velu.Velu.VeluDeg2Data.kernel_point_on_curve
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluDeg2Data E} :
-- imply
  (0 : k)² = d.x₀³ + E.A * d.x₀ + E.B := by
-- proof
  linear_combination -d.is_root

/--
[AffinePoint.wQ_expanded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev Velu.Velu.AffinePoint.wQ_expanded
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.wQ = 2 * Q.y² + (3 * Q.x² + E.A) * Q.x :=
-- proof
  rfl

/--
[AffinePoint.uQ_eq_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev Velu.Velu.AffinePoint.uQ_eq_curve
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.uQ = 2 * (Q.x³ + E.A * Q.x + E.B) := by
-- proof
  simp only [AffinePoint.uQ]
  linear_combination 2 * Q.on_curve

/--
[AffinePoint.wQ_eq_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev Velu.Velu.AffinePoint.wQ_eq_curve
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.wQ = 5 * Q.x³ + 3 * E.A * Q.x + 2 * E.B := by
-- proof
  simp only [AffinePoint.wQ, AffinePoint.uQ, AffinePoint.tQ]
  linear_combination 2 * Q.on_curve

/--
[imageCurve_A](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev imageCurve_A_eq
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluDeg2Data E} :
-- imply
  d.imageCurve.A = d.A' := by
-- proof
  apply d.imageCurve_A

/--
[imageCurve_B](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev imageCurve_B_eq
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluDeg2Data E} :
-- imply
  d.imageCurve.B = d.B' := by
-- proof
  apply d.imageCurve_B

/--
[AffinePoint.tQ_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev tQ_val_eq
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.tQ = 3 * Q.x² + E.A := by
-- proof
  apply Q.tQ_val

/--
[AffinePoint.uQ_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev uQ_val_eq
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.uQ = 2 * Q.y² := by
-- proof
  apply Q.uQ_val

/--
[AffinePoint.wQ_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev wQ_val_eq
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.wQ = Q.uQ + Q.tQ * Q.x := by
-- proof
  apply Q.wQ_val

/--
[imageCurve_A](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev imageCurve_A_eq_2
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluOddData E} :
-- imply
  d.imageCurve.A = d.A' := by
-- proof
  apply d.imageCurve_A

/--
[imageCurve_B](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
public abbrev imageCurve_B_eq_2
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluOddData E} :
-- imply
  d.imageCurve.B = d.B' := by
-- proof
  apply d.imageCurve_B


/--
[lemma_5_1_first_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma main
  [Field k]
  {u v : k[X]}
-- given
  (h : IsCoprime u v) :
-- imply
  u.wronskian v = 0 ↔ derivative u = 0 ∧ derivative v = 0 :=
-- proof
  lemma_5_1_first_iff h

/--
[lemma_5_1_second_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma lemma_5_1_second_iff_path
  [Field k]
  {u : k[X]} :
-- imply
  derivative u = 0 ↔ ∃ g : k[X], expand k (ringChar k) g = u :=
-- proof
  lemma_5_1_second_iff

/--
[lemma_5_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma lemma_5_1_path
  [Field k]
  {u v : k[X]}
-- given
  (h : IsCoprime u v) :
-- imply
  u.wronskian v = 0 ↔ (∃ f : k[X], expand k (ringChar k) f = u) ∧ (∃ g : k[X], expand k (ringChar k) g = v) :=
-- proof
  lemma_5_1 h

/--
[kernel_point_on_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma kernel_point_on_curve_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluDeg2Data E} :
-- imply
  (0 : k)² = d.x₀³ + E.A * d.x₀ + E.B :=
-- proof
  Velu.Velu.VeluDeg2Data.kernel_point_on_curve

/--
[AffinePoint.wQ_expanded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma wQ_expanded_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.wQ = 2 * Q.y² + (3 * Q.x² + E.A) * Q.x :=
-- proof
  Velu.Velu.AffinePoint.wQ_expanded

/--
[AffinePoint.uQ_eq_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma uQ_eq_curve_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.uQ = 2 * (Q.x³ + E.A * Q.x + E.B) :=
-- proof
  Velu.Velu.AffinePoint.uQ_eq_curve

/--
[AffinePoint.wQ_eq_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma wQ_eq_curve_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.wQ = 5 * Q.x³ + 3 * E.A * Q.x + 2 * E.B :=
-- proof
  Velu.Velu.AffinePoint.wQ_eq_curve

/--
[imageCurve_A](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma imageCurve_A_eq_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluDeg2Data E} :
-- imply
  d.imageCurve.A = d.A' :=
-- proof
  imageCurve_A_eq

/--
[imageCurve_B](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma imageCurve_B_eq_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluDeg2Data E} :
-- imply
  d.imageCurve.B = d.B' :=
-- proof
  imageCurve_B_eq

/--
[AffinePoint.tQ_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma tQ_val_eq_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.tQ = 3 * Q.x² + E.A :=
-- proof
  tQ_val_eq

/--
[AffinePoint.uQ_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma uQ_val_eq_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.uQ = 2 * Q.y² :=
-- proof
  uQ_val_eq

/--
[AffinePoint.wQ_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma wQ_val_eq_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {Q : AffinePoint E} :
-- imply
  Q.wQ = Q.uQ + Q.tQ * Q.x :=
-- proof
  wQ_val_eq

/--
[imageCurve_A](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma imageCurve_A_eq_2_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluOddData E} :
-- imply
  d.imageCurve.A = d.A' :=
-- proof
  imageCurve_A_eq_2

/--
[imageCurve_B](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IsogenyKernels.lean)
-/
@[path]
private lemma imageCurve_B_eq_2_path
  [Field k]
  {E : ShortWeierstrassCurve k}
  {d : VeluOddData E} :
-- imply
  d.imageCurve.B = d.B' :=
-- proof
  imageCurve_B_eq_2


-- created on 2026-10-23
-- updated on 2026-12-16
