module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Def.v1.Atlas.ArithmeticGeometry.code.HilbertSymbol.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxHeartbeats 999999
open hilbertSymbol padicHilbertSymbol realHilbertSymbol HilbertSymbol Polynomial
open scoped Classical


/--
[eq_one_or_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma main
  [Field F]
-- given
  (a b : Fˣ) :
-- imply
  hilbertSymbol F a b = 1 ∨ hilbertSymbol F a b = -1 := by
-- proof
  unfold hilbertSymbol; split_ifs <;> simp

/--
[sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_sq_path
  [Field F]
-- given
  (a b : Fˣ) :
-- imply
  hilbertSymbol F a b ^ 2 = 1 := by
-- proof
  obtain h | h := main a b <;> simp [h]

/--
[ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_ne_zero_path
  [Field F]
-- given
  (a b : Fˣ) :
-- imply
  hilbertSymbol F a b ≠ 0 := by
-- proof
  obtain h | h := main a b <;> simp [h]

/--
[eq_one_or_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma padicHilbertSymbol_eq_one_or_neg_one_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ∨ padicHilbertSymbol p a b = -1 :=
-- proof
  main a b

/--
[sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma padicHilbertSymbol_sq_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b ^ 2 = 1 :=
-- proof
  hilbertSymbol_sq_path a b

/--
[ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma padicHilbertSymbol_ne_zero_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b ≠ 0 :=
-- proof
  hilbertSymbol_ne_zero_path a b

/--
[eq_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma padicHilbertSymbol_eq_one_iff_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  padicHilbertSymbol p a b = 1 ↔ ∃ x y : ℚ_[p], (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y² = 1 :=
-- proof
  hilbertSymbol.eq_one_iff

/--
[eq_neg_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma padicHilbertSymbol_eq_neg_one_iff_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  padicHilbertSymbol p a b = -1 ↔ ¬∃ x y : ℚ_[p], (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y² = 1 :=
-- proof
  hilbertSymbol.eq_neg_one_iff

/--
[eq_one_or_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_eq_one_or_neg_one_path
-- given
  (a b : ℝˣ) :
-- imply
  realHilbertSymbol a b = 1 ∨ realHilbertSymbol a b = -1 :=
-- proof
  main a b

/--
[sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_sq_path
-- given
  (a b : ℝˣ) :
-- imply
  realHilbertSymbol a b ^ 2 = 1 :=
-- proof
  hilbertSymbol_sq_path a b

/--
[ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_ne_zero_path
-- given
  (a b : ℝˣ) :
-- imply
  realHilbertSymbol a b ≠ 0 :=
-- proof
  hilbertSymbol_ne_zero_path a b

/--
[isSolvable_of_pos_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_isSolvable_of_pos_left_path
  {a b : ℝˣ}
-- given
  (h_a : (0 : ℝ) < (a : ℝ)) :
-- imply
  HilbertSymbol.IsSolvable ℝ a b := by
-- proof
  refine ⟨√((a : ℝ)⁻¹), 0, ?_⟩
  simp only [mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
  rw [_root_.sq, ← Real.sqrt_mul (inv_nonneg.mpr (le_of_lt h_a)),
    Real.sqrt_mul_self (inv_nonneg.mpr (le_of_lt h_a))]
  exact mul_inv_cancel₀ (ne_of_gt h_a)

/--
[isSolvable_of_pos_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_isSolvable_of_pos_right_path
  {a b : ℝˣ}
-- given
  (h_b : (0 : ℝ) < (b : ℝ)) :
-- imply
  HilbertSymbol.IsSolvable ℝ a b := by
-- proof
  refine ⟨0, √((b : ℝ)⁻¹), ?_⟩
  simp only [mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
  rw [_root_.sq, ← Real.sqrt_mul (inv_nonneg.mpr (le_of_lt h_b)),
    Real.sqrt_mul_self (inv_nonneg.mpr (le_of_lt h_b))]
  exact mul_inv_cancel₀ (ne_of_gt h_b)

/--
[not_isSolvable_of_both_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_not_isSolvable_of_both_neg_path
  {a b : ℝˣ}
-- given
  (h_a : (a : ℝ) < 0)
  (h_b : (b : ℝ) < 0) :
-- imply
  ¬HilbertSymbol.IsSolvable ℝ a b := by
-- proof
  rintro ⟨x, y, h_xy⟩
  have h1 : (a : ℝ) * x² ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt h_a) (sq_nonneg x)
  have h2 : (b : ℝ) * y² ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt h_b) (sq_nonneg y)
  linarith

/--
[eq_neg_one_iff_both_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_eq_neg_one_iff_both_neg_path
  {a b : ℝˣ} :
-- imply
  realHilbertSymbol a b = -1 ↔ (a : ℝ) < 0 ∧ (b : ℝ) < 0 := by
-- proof
  rw [realHilbertSymbol, hilbertSymbol.eq_neg_one_iff]
  constructor
  ·
    intro hns
    constructor
    ·
      by_contra h_a
      push Not at h_a
      exact hns (realHilbertSymbol_isSolvable_of_pos_left_path (lt_of_le_of_ne h_a (Ne.symm a.ne_zero)))
    ·
      by_contra h_b
      push Not at h_b
      exact hns (realHilbertSymbol_isSolvable_of_pos_right_path (lt_of_le_of_ne h_b (Ne.symm b.ne_zero)))
  ·
    rintro ⟨h_a, h_b⟩
    exact realHilbertSymbol_not_isSolvable_of_both_neg_path h_a h_b

/--
[IsSolvable.representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_IsSolvable_representsZero_path
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : IsSolvable F a b) :
-- imply
  RepresentsZero F a b := by
-- proof
  obtain ⟨x₀, y₀, h_xy⟩ := h
  exact ⟨x₀, y₀, 1, Or.inr (Or.inr one_ne_zero), by rwa [one_pow, eq_comm]⟩

/--
[y_ne_zero_of_binary_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_y_ne_zero_of_binary_zero_path
  [Field F]
  [CharZero F]
  {a b : Fˣ}
  {x₀ y₀ : F}
-- given
  (h_x0 : x₀ ≠ 0)
  (h_0 : (a : F) * x₀² + (b : F) * y₀² = 0) :
-- imply
  y₀ ≠ 0 := by
-- proof
  intro h_y
  rw [h_y, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h_0
  obtain h_a | h_x := mul_eq_zero.mp h_0
  · exact a.ne_zero h_a
  · exact h_x0 (pow_eq_zero_iff two_ne_zero |>.mp h_x)

/--
[binary_form_represents_all](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_binary_form_represents_all_path
  [Field F]
  [CharZero F]
  {a b : Fˣ}
  {x₀ y₀ c : F}
-- given
  (h_x0 : x₀ ≠ 0)
  (h_0 : (a : F) * x₀² + (b : F) * y₀² = 0) :
-- imply
  ∃ x y : F, (a : F) * x² + (b : F) * y² = c := by
-- proof
  set α := y₀ / x₀
  have hα : α ≠ 0 := div_ne_zero (HilbertSymbol_y_ne_zero_of_binary_zero_path h_x0 h_0) h_x0
  have h_a : (a : F) = -(b : F) * α² := by
    have h_x02 : x₀² ≠ 0 := pow_ne_zero 2 h_x0
    rw [div_pow,
      show -(b : F) * (y₀² / x₀²) = -(b : F) * y₀² / x₀² by ring,
      eq_div_iff h_x02]
    linear_combination h_0
  refine ⟨(c / (b : F) - 1) / (2 * α), (1 + c / (b : F)) / 2, ?_⟩
  rw [h_a]; field_simp; ring

/--
[RepresentsZero.isSolvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_RepresentsZero_isSolvable_path
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : RepresentsZero F a b) :
-- imply
  IsSolvable F a b := by
-- proof
  obtain ⟨x, y, z, h_ne, h_eq⟩ := h
  if h_z : z ≠ 0 then
    refine ⟨x / z, y / z, ?_⟩
    have hz2 : z² ≠ 0 := pow_ne_zero 2 h_z
    rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_one_iff_eq hz2]
    simpa using h_eq.symm
  else
    push Not at h_z; subst h_z
    rw [zero_pow (by norm_num : 2 ≠ 0)] at h_eq
    have h_0 : (a : F) * x² + (b : F) * y² = 0 := h_eq.symm
    refine HilbertSymbol_binary_form_represents_all_path ?_ h_0
    obtain h_x | h_y | hz' := h_ne
    · exact h_x
    ·
      intro hx_eq
      rw [hx_eq, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at h_0
      obtain h_b | hy2 := mul_eq_zero.mp h_0
      · exact b.ne_zero h_b
      · exact h_y (pow_eq_zero_iff two_ne_zero |>.mp hy2)
    · exact absurd rfl hz'

/--
[isSolvable_iff_representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_isSolvable_iff_representsZero_path
  [Field F]
  [CharZero F]
  {a b : Fˣ} :
-- imply
  IsSolvable F a b ↔ RepresentsZero F a b :=
-- proof
  ⟨HilbertSymbol_IsSolvable_representsZero_path, HilbertSymbol_RepresentsZero_isSolvable_path⟩

/--
[IsNormFromSqrtExt.representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_IsNormFromSqrtExt_representsZero_path
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : IsNormFromSqrtExt F a b) :
-- imply
  RepresentsZero F a b := by
-- proof
  obtain ⟨z, y, h_zy⟩ := h
  refine ⟨1, y, z, Or.inl one_ne_zero, ?_⟩
  rw [one_pow, mul_one]; linear_combination h_zy

/--
[RepresentsZero.isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_RepresentsZero_isNormFromSqrtExt_path
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : RepresentsZero F a b) :
-- imply
  IsNormFromSqrtExt F a b := by
-- proof
  obtain ⟨x, y, z, h_ne, h_eq⟩ := h
  if h_x : x ≠ 0 then
    refine ⟨z / x, y / x, ?_⟩
    have hx2 : x² ≠ 0 := pow_ne_zero 2 h_x
    field_simp; linear_combination h_eq
  else
    push Not at h_x; subst h_x
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at h_eq
    have h_y : y ≠ 0 := by
      obtain h1 | h2 | h3 := h_ne
      · exact absurd rfl h1
      · exact h2
      ·
        intro hy_eq
        rw [hy_eq, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h_eq
        exact h3 (pow_eq_zero_iff two_ne_zero |>.mp h_eq)
    have h_z : z ≠ 0 := by
      intro hz_eq; rw [hz_eq, zero_pow (by norm_num : 2 ≠ 0)] at h_eq
      obtain h_b | hy2 := mul_eq_zero.mp h_eq.symm
      · exact b.ne_zero h_b
      · exact h_y (pow_eq_zero_iff two_ne_zero |>.mp hy2)
    set γ := z / y
    have hγ : γ ≠ 0 := div_ne_zero h_z h_y
    have hb_eq : (b : F) = γ² := by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 h_y)]
      simpa using h_eq.symm
    refine ⟨((a : F) + 1) / 2, ((a : F) - 1) / (2 * γ), ?_⟩
    rw [hb_eq]; field_simp; ring

/--
[representsZero_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path
  [Field F]
  [CharZero F]
  {a b : Fˣ} :
-- imply
  RepresentsZero F a b ↔ IsNormFromSqrtExt F a b :=
-- proof
  ⟨HilbertSymbol_RepresentsZero_isNormFromSqrtExt_path, HilbertSymbol_IsNormFromSqrtExt_representsZero_path⟩

/--
[toZpDiv_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_toZpDiv_coe_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]}
-- given
  (h : ‖a‖ ≤ ‖b‖) :
-- imply
  (↑(toZpDiv h) : ℚ_[p]) = a / b :=
-- proof
  rfl

/--
[ne_zero_of_norm_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_ne_zero_of_norm_le_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]}
-- given
  (h_a : a ≠ 0)
  (h : ‖a‖ ≤ ‖b‖) :
-- imply
  b ≠ 0 := by
-- proof
  intro h_b; rw [h_b, norm_zero] at h
  exact absurd h (not_le.mpr (norm_pos_iff.mpr h_a))

/--
[exists_max_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_exists_max_norm_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {x y z : ℚ_[p]}
-- given
  (h_ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
-- imply
  (‖y‖ ≤ ‖x‖ ∧ ‖z‖ ≤ ‖x‖ ∧ x ≠ 0) ∨ (‖x‖ ≤ ‖y‖ ∧ ‖z‖ ≤ ‖y‖ ∧ y ≠ 0) ∨ (‖x‖ ≤ ‖z‖ ∧ ‖y‖ ≤ ‖z‖ ∧ z ≠ 0) := by
-- proof
  obtain h_xy | h_xy := le_or_gt ‖x‖ ‖y‖
  ·
    obtain h_yz | h_yz := le_or_gt ‖y‖ ‖z‖
    ·
      right; right
      exact ⟨le_trans h_xy h_yz, h_yz,
        h_ne.elim (HilbertSymbol_ne_zero_of_norm_le_path · (le_trans h_xy h_yz))
          (·.elim (HilbertSymbol_ne_zero_of_norm_le_path · h_yz) id)⟩
    ·
      right; left
      exact ⟨h_xy, le_of_lt h_yz,
        h_ne.elim (HilbertSymbol_ne_zero_of_norm_le_path · h_xy)
          (·.elim id (HilbertSymbol_ne_zero_of_norm_le_path · (le_of_lt h_yz)))⟩
  ·
    obtain h_xz | h_xz := le_or_gt ‖x‖ ‖z‖
    ·
      right; right
      exact ⟨h_xz, le_trans (le_of_lt h_xy) h_xz,
        h_ne.elim (HilbertSymbol_ne_zero_of_norm_le_path · h_xz)
          (·.elim (HilbertSymbol_ne_zero_of_norm_le_path · (le_trans (le_of_lt h_xy) h_xz)) id)⟩
    ·
      left
      exact ⟨le_of_lt h_xy, le_of_lt h_xz,
        h_ne.elim id
          (·.elim (HilbertSymbol_ne_zero_of_norm_le_path · (le_of_lt h_xy))
            (HilbertSymbol_ne_zero_of_norm_le_path · (le_of_lt h_xz)))⟩

/--
[primitive_of_x_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_primitive_of_x_max_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
  {x y z : ℚ_[p]}
-- given
  (h_x : x ≠ 0)
  (h_yx : ‖y‖ ≤ ‖x‖)
  (h_zx : ‖z‖ ≤ ‖x‖)
  (h_eq : z² = (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) :
-- imply
  HasPrimitiveSolution a b := by
-- proof
  refine ⟨1, toZpDiv h_yx, toZpDiv h_zx, Or.inl isUnit_one, ?_⟩
  simp only [HilbertSymbol_toZpDiv_coe_path, PadicInt.coe_one, one_pow, mul_one, div_pow]
  have hsplit : (a : ℚ_[p]) + (b : ℚ_[p]) * (y² / x²) =
    ((a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) / x² := by
    field_simp [h_x]
  rw [hsplit, h_eq]

/--
[primitive_of_y_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_primitive_of_y_max_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
  {x y z : ℚ_[p]}
-- given
  (h_y : y ≠ 0)
  (h_xy : ‖x‖ ≤ ‖y‖)
  (h_zy : ‖z‖ ≤ ‖y‖)
  (h_eq : z² = (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) :
-- imply
  HasPrimitiveSolution a b := by
-- proof
  refine ⟨toZpDiv h_xy, 1, toZpDiv h_zy, Or.inr (Or.inl isUnit_one), ?_⟩
  simp only [HilbertSymbol_toZpDiv_coe_path, PadicInt.coe_one, one_pow, mul_one, div_pow]
  have hsplit : (a : ℚ_[p]) * (x² / y²) + (b : ℚ_[p]) =
    ((a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) / y² := by
    field_simp [h_y]
  rw [hsplit, h_eq]

/--
[primitive_of_z_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_primitive_of_z_max_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
  {x y z : ℚ_[p]}
-- given
  (h_z : z ≠ 0)
  (h_xz : ‖x‖ ≤ ‖z‖)
  (h_yz : ‖y‖ ≤ ‖z‖)
  (h_eq : z² = (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) :
-- imply
  HasPrimitiveSolution a b := by
-- proof
  refine ⟨toZpDiv h_xz, toZpDiv h_yz, 1, Or.inr (Or.inr isUnit_one), ?_⟩
  simp only [HilbertSymbol_toZpDiv_coe_path, PadicInt.coe_one, one_pow, div_pow]
  have hsplit : (a : ℚ_[p]) * (x² / z²) + (b : ℚ_[p]) * (y² / z²) =
    ((a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) / z² := by field_simp
  rw [hsplit, ← h_eq, div_self (pow_ne_zero 2 h_z)]

/--
[RepresentsZero.hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_RepresentsZero_hasPrimitiveSolution_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
-- given
  (h : RepresentsZero ℚ_[p] a b) :
-- imply
  HasPrimitiveSolution a b := by
-- proof
  obtain ⟨x, y, z, h_ne, h_eq⟩ := h
  obtain ⟨h_yx, h_zx, h_x⟩ | ⟨h_xy, h_zy, h_y⟩ | ⟨h_xz, h_yz, h_z⟩ := HilbertSymbol_exists_max_norm_path h_ne
  · exact HilbertSymbol_primitive_of_x_max_path h_x h_yx h_zx h_eq
  · exact HilbertSymbol_primitive_of_y_max_path h_y h_xy h_zy h_eq
  · exact HilbertSymbol_primitive_of_z_max_path h_z h_xz h_yz h_eq

/--
[HasPrimitiveSolution.representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_HasPrimitiveSolution_representsZero_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
-- given
  (h : HasPrimitiveSolution a b) :
-- imply
  RepresentsZero ℚ_[p] a b := by
-- proof
  obtain ⟨x, y, z, hunit, h_eq⟩ := h
  refine ⟨↑x, ↑y, ↑z, ?_, h_eq.symm⟩
  obtain hu | hu | hu := hunit
  ·
    left
    exact PadicInt.coe_ne_zero.mpr hu.ne_zero
  ·
    right
    left
    exact PadicInt.coe_ne_zero.mpr hu.ne_zero
  ·
    right
    right
    exact PadicInt.coe_ne_zero.mpr hu.ne_zero

/--
[representsZero_iff_hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_representsZero_iff_hasPrimitiveSolution_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  RepresentsZero ℚ_[p] a b ↔ HasPrimitiveSolution a b :=
-- proof
  ⟨HilbertSymbol_RepresentsZero_hasPrimitiveSolution_path, HilbertSymbol_HasPrimitiveSolution_representsZero_path⟩

/--
[lemma_10_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_lemma_10_2_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  IsSolvable ℚ_[p] a b ↔ RepresentsZero ℚ_[p] a b :=
-- proof
  HilbertSymbol_isSolvable_iff_representsZero_path

/--
[isSolvable_iff_hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_isSolvable_iff_hasPrimitiveSolution_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  IsSolvable ℚ_[p] a b ↔ HasPrimitiveSolution a b := by
-- proof
  rw [HilbertSymbol_isSolvable_iff_representsZero_path, HilbertSymbol_representsZero_iff_hasPrimitiveSolution_path]

/--
[isSolvable_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_isSolvable_iff_isNormFromSqrtExt_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  IsSolvable ℚ_[p] a b ↔ IsNormFromSqrtExt ℚ_[p] a b := by
-- proof
  rw [HilbertSymbol_isSolvable_iff_representsZero_path, HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path]

/--
[hasPrimitiveSolution_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_hasPrimitiveSolution_iff_isNormFromSqrtExt_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  HasPrimitiveSolution a b ↔ IsNormFromSqrtExt ℚ_[p] a b := by
-- proof
  rw [← HilbertSymbol_representsZero_iff_hasPrimitiveSolution_path, HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path]

/--
[hilbert_eq_one_iff_representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_hilbert_eq_one_iff_representsZero_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ↔ RepresentsZero ℚ_[p] a b := by
-- proof
  rw [padicHilbertSymbol_eq_one_iff_path]
  change HilbertSymbol.IsSolvable ℚ_[p] a b ↔ RepresentsZero ℚ_[p] a b
  exact HilbertSymbol_isSolvable_iff_representsZero_path

/--
[hilbert_eq_one_iff_hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_hilbert_eq_one_iff_hasPrimitiveSolution_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ↔ HasPrimitiveSolution a b := by
-- proof
  rw [padicHilbertSymbol_eq_one_iff_path]; exact HilbertSymbol_isSolvable_iff_hasPrimitiveSolution_path a b

/--
[hilbert_eq_one_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_hilbert_eq_one_iff_isNormFromSqrtExt_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ↔ IsNormFromSqrtExt ℚ_[p] a b := by
-- proof
  rw [padicHilbertSymbol_eq_one_iff_path]; exact HilbertSymbol_isSolvable_iff_isNormFromSqrtExt_path a b

/--
[hilbert_neg_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_hilbert_neg_self_path
  [Field F]
  [CharZero F]
-- given
  (c : Fˣ) :
-- imply
  hilbertSymbol F (-c) c = 1 := by
-- proof
  rw [eq_one_iff]
  refine ⟨((c : F)⁻¹ - 1) / 2, (1 + (c : F)⁻¹) / 2, ?_⟩
  have hc : (c : F) ≠ 0 := c.ne_zero
  simp only [Units.val_neg]
  field_simp
  ring

/--
[isNormFromSqrtExt_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_isNormFromSqrtExt_mul_path
  [Field F]
  [CharZero F]
  {a b c : Fˣ}
-- given
  (h_a : HilbertSymbol.IsNormFromSqrtExt F a c)
  (h_b : HilbertSymbol.IsNormFromSqrtExt F b c) :
-- imply
  HilbertSymbol.IsNormFromSqrtExt F (a * b) c := by
-- proof
  obtain ⟨z₀, w₀, h₀⟩ := h_a
  obtain ⟨z₁, w₁, h₁⟩ := h_b
  refine ⟨z₀ * z₁ + (c : F) * w₀ * w₁, z₀ * w₁ + z₁ * w₀, ?_⟩
  simp only [Units.val_mul]
  linear_combination (z₁² - ↑c * w₁²) * h₀ + (↑a : F) * h₁

/--
[isSolvable_mul_of_isSolvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_isSolvable_mul_of_isSolvable_path
  [Field F]
  [CharZero F]
  {a b c : Fˣ}
-- given
  (h_a : HilbertSymbol.IsSolvable F a c)
  (h_b : HilbertSymbol.IsSolvable F b c) :
-- imply
  HilbertSymbol.IsSolvable F (a * b) c := by
-- proof
  rw [HilbertSymbol_isSolvable_iff_representsZero_path,
    HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path]
  apply hilbertSymbol_isNormFromSqrtExt_mul_path
  · exact (HilbertSymbol_isSolvable_iff_representsZero_path.mp h_a |>
      HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path.mp)
  · exact (HilbertSymbol_isSolvable_iff_representsZero_path.mp h_b |>
      HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path.mp)

/--
[isSolvable_inv_of_isSolvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_isSolvable_inv_of_isSolvable_path
  [Field F]
  [CharZero F]
  {a c : Fˣ}
-- given
  (h : HilbertSymbol.IsSolvable F a c) :
-- imply
  HilbertSymbol.IsSolvable F a⁻¹ c := by
-- proof
  obtain ⟨x₀, y₀, h_xy⟩ := h
  refine ⟨(a : F) * x₀, y₀, ?_⟩
  simp only [Units.val_inv_eq_inv_val, mul_pow]
  have : (↑a : F)⁻¹ * ((↑a : F)² * x₀²) = ↑a * x₀² := by field_simp
  rwa [this]

/--
[hilbert_mul_of_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_hilbert_mul_of_eq_one_path
  [Field F]
  [CharZero F]
  {a c : Fˣ}
-- given
  (b : Fˣ)
  (h : hilbertSymbol F a c = 1) :
-- imply
  hilbertSymbol F a c * hilbertSymbol F b c = hilbertSymbol F (a * b) c := by
-- proof
  rw [h, one_mul]
  have h_a : HilbertSymbol.IsSolvable F a c := eq_one_iff.mp h
  obtain h_b | h_b := main b c <;> obtain hab | hab := main (a * b) c
  · rw [h_b, hab]
  ·
    exfalso
    exact eq_neg_one_iff.mp hab (hilbertSymbol_isSolvable_mul_of_isSolvable_path h_a (eq_one_iff.mp h_b))
  ·
    exfalso
    have habs := eq_one_iff.mp hab
    have hbs := hilbertSymbol_isSolvable_mul_of_isSolvable_path (hilbertSymbol_isSolvable_inv_of_isSolvable_path h_a) habs
    rw [show (a⁻¹ * (a * b) : Fˣ) = b by simp] at hbs
    exact eq_neg_one_iff.mp h_b hbs
  · rw [h_b, hab]

/--
[hilbert_self_eq_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma hilbertSymbol_hilbert_self_eq_neg_one_path
  [Field F]
  [CharZero F]
-- given
  (c : Fˣ) :
-- imply
  hilbertSymbol F c c = hilbertSymbol F (-1) c := by
-- proof
  have h_neg_c : hilbertSymbol F (-c) c = 1 := hilbertSymbol_hilbert_neg_self_path c
  have key := hilbertSymbol_hilbert_mul_of_eq_one_path (a := -c) (b := -1) (c := c) (h := h_neg_c)
  simp only [h_neg_c, one_mul] at key
  simp only [show (-c * -1 : Fˣ) = c by ext; simp] at key
  exact key.symm

/--
[unitZpToQp_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_unitZpToQp_coe_path
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (u : ℤ_[p]ˣ) :
-- imply
  (unitZpToQp u : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) := by
-- proof
  simp [unitZpToQp, Units.coe_map]
set_option maxHeartbeats 800000 in

/--
[chevalley_warning_hensel_lift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_chevalley_warning_hensel_lift_path
  {p : ℕ} [Fact p.Prime]
-- given
  (h_odd : p ≠ 2)
  (u v : ℤ_[p]ˣ) :
-- imply
  ∃ (x₀ y₀ : ℤ_[p]) (z₀ : ℤ_[p]ˣ), (z₀ : ℤ_[p])² = (u : ℤ_[p]) * x₀² + (v : ℤ_[p]) * y₀² := by
-- proof
  have hp := Fact.out (p := Nat.Prime p)
  have hu_unit : IsUnit (PadicInt.toZMod (u : ℤ_[p])) :=
    RingHom.isUnit_map PadicInt.toZMod u.isUnit
  have hv_unit : IsUnit (PadicInt.toZMod (v : ℤ_[p])) :=
    RingHom.isUnit_map PadicInt.toZMod v.isUnit
  set u_bar := hu_unit.unit
  set v_bar := hv_unit.unit
  have hu_bar_val : (u_bar : ZMod p) = PadicInt.toZMod (u : ℤ_[p]) := by
    simp [u_bar, IsUnit.unit_spec]
  have hv_bar_val : (v_bar : ZMod p) = PadicInt.toZMod (v : ℤ_[p]) := by
    simp [v_bar, IsUnit.unit_spec]
  have hcard : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card p]
    exact Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hp h_odd)
  have hu_ne : (u_bar : ZMod p) ≠ 0 := Units.ne_zero _
  have hv_ne : (v_bar : ZMod p) ≠ 0 := Units.ne_zero _
  have hf : (C (u_bar : ZMod p) * X² - C 1).degree = 2 := by
    rw [degree_sub_eq_left_of_degree_lt]
    · simp [degree_C_mul_X_pow 2 hu_ne]
    ·
      rw [degree_C_mul_X_pow 2 hu_ne]
      simp
  have hg : (C (v_bar : ZMod p) * X²).degree = 2 := by
    simp [degree_C_mul_X_pow 2 hv_ne]
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
  have hab' : (u_bar : ZMod p) * a² + (v_bar : ZMod p) * b² = 1 := by
    have : (u_bar : ZMod p) * a² - 1 + (v_bar : ZMod p) * b² = 0 := by
      convert hab using 1
      simp [eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination this
  obtain ⟨a_lift, ha_lift⟩ := ZMod.ringHom_surjective PadicInt.toZMod a
  obtain ⟨b_lift, hb_lift⟩ := ZMod.ringHom_surjective PadicInt.toZMod b
  set c := (u : ℤ_[p]) * a_lift² + (v : ℤ_[p]) * b_lift² with hc_def
  have hc_mod : PadicInt.toZMod c = 1 := by
    simp only [hc_def, map_add, map_mul, map_pow, ha_lift, hb_lift,
      ← hu_bar_val, ← hv_bar_val]
    exact hab'
  have hnorm_1_sub_c : ‖(1 : ℤ_[p]) - c‖ < 1 := by
    have hmem : (1 - c) ∈ RingHom.ker PadicInt.toZMod :=
      show PadicInt.toZMod (1 - c) = 0 by simp [map_sub, map_one, hc_mod]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hmem
    exact (PadicInt.norm_lt_one_iff_dvd _).2 hmem
  have hnorm_two : ‖(2 : ℤ_[p])‖ = 1 := by
    have h1 : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ¬ (‖(2 : ℤ_[p])‖ < 1) := by
      rw [show (2 : ℤ_[p]) = ((2 : ℤ) : ℤ_[p]) by push_cast; ring]
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      intro hdvd
      have h3 : p ∣ 2 := by exact_mod_cast hdvd
      have h4 := Nat.le_of_dvd (by norm_num) h3
      have h5 := hp.two_le
      omega
    linarith
  have h_aeval : Polynomial.aeval (1 : ℤ_[p]) (X² - C c : Polynomial ℤ_[p]) = 1 - c := by
    simp [aeval_def]
  have h_deriv : Polynomial.aeval (1 : ℤ_[p])
    (Polynomial.derivative (X² - C c : Polynomial ℤ_[p])) = 2 := by
    simp [derivative_sub, derivative_pow, derivative_C, derivative_X, aeval_def]
  have hensel_hyp : ‖Polynomial.aeval (1 : ℤ_[p]) (X² - C c : Polynomial ℤ_[p])‖ <
    ‖Polynomial.aeval (1 : ℤ_[p])
      (Polynomial.derivative (X² - C c : Polynomial ℤ_[p]))‖² := by
    rwa [h_aeval, h_deriv, hnorm_two, one_pow]
  obtain ⟨z₀, hz₀_eval, hz₀_close, _, _⟩ := hensels_lemma hensel_hyp
  have hz₀_sq : z₀² = c := by
    simp [aeval_def] at hz₀_eval
    linear_combination hz₀_eval
  have hz₀_close' : ‖z₀ - 1‖ < 1 := by
    have : ‖z₀ - 1‖ < ‖Polynomial.aeval (1 : ℤ_[p])
      (Polynomial.derivative (X² - C c : Polynomial ℤ_[p]))‖ := hz₀_close
    rwa [h_deriv, hnorm_two] at this
  have hz₀_unit : IsUnit z₀ := by
    rw [PadicInt.isUnit_iff]
    have h1 : ‖(1 : ℤ_[p])‖ = 1 := by simp
    have h_ne : ‖z₀ - 1‖ ≠ ‖(1 : ℤ_[p])‖ := by
      rw [h1]; exact ne_of_lt hz₀_close'
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_ne
    rw [sub_add_cancel] at this
    rw [this, h1, max_eq_right (le_of_lt hz₀_close')]
  refine ⟨a_lift, b_lift, hz₀_unit.unit, ?_⟩
  rw [IsUnit.unit_spec, hz₀_sq]

/--
[hilbert_symbol_units_eq_one_of_odd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma HilbertSymbol_hilbert_symbol_units_eq_one_of_odd_path
  {p : ℕ} [Fact p.Prime]
-- given
  (h_odd : p ≠ 2)
  (u v : ℤ_[p]ˣ) :
-- imply
  padicHilbertSymbol p (unitZpToQp u) (unitZpToQp v) = 1 := by
-- proof
  rw [padicHilbertSymbol_eq_one_iff_path]
  obtain ⟨x₀, y₀, z₀, h_z⟩ := HilbertSymbol_chevalley_warning_hensel_lift_path (p := p) (h_odd := h_odd) (u := u) (v := v)
  have hz_qp : ((z₀ : ℤ_[p]) : ℚ_[p])² =
    ((u : ℤ_[p]) : ℚ_[p]) * (x₀ : ℚ_[p])² +
    ((v : ℤ_[p]) : ℚ_[p]) * (y₀ : ℚ_[p])² := by
    have := congrArg (PadicInt.Coe.ringHom (p := p)) h_z
    simp only [map_pow, map_mul, map_add] at this
    exact this
  have hz_ne : ((z₀ : ℤ_[p]) : ℚ_[p]) ≠ 0 := by simp [z₀.ne_zero]
  refine ⟨↑x₀ / ↑(z₀ : ℤ_[p]), ↑y₀ / ↑(z₀ : ℤ_[p]), ?_⟩
  rw [HilbertSymbol_unitZpToQp_coe_path, HilbertSymbol_unitZpToQp_coe_path,
    div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hz_ne)]
  simpa using hz_qp.symm

/--
[eq_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_eq_one_iff_path
  {a b : ℝˣ} :
-- imply
  realHilbertSymbol a b = 1 ↔ ∃ x y : ℝ, (a : ℝ) * x² + (b : ℝ) * y² = 1 := by
-- proof
  rw [realHilbertSymbol, hilbertSymbol.eq_one_iff]
  rfl

/--
[eq_neg_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/
@[path]
private lemma realHilbertSymbol_eq_neg_one_iff_path
  {a b : ℝˣ} :
-- imply
  realHilbertSymbol a b = -1 ↔ ¬∃ x y : ℝ, (a : ℝ) * x² + (b : ℝ) * y² = 1 := by
-- proof
  rw [realHilbertSymbol, hilbertSymbol.eq_neg_one_iff]
  rfl

/--
[eq_one_or_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.eq_one_or_neg_one
  [Field F]
  (a b : Fˣ) :
-- imply
  hilbertSymbol F a b = 1 ∨ hilbertSymbol F a b = -1 :=
  main (a := a) (b := b)

/--
[sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.sq
  [Field F]
  (a b : Fˣ) :
-- imply
  hilbertSymbol F a b ^ 2 = 1 :=
  hilbertSymbol_sq_path (a := a) (b := b)

/--
[ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.ne_zero
  [Field F]
  (a b : Fˣ) :
-- imply
  hilbertSymbol F a b ≠ 0 :=
  hilbertSymbol_ne_zero_path (a := a) (b := b)

/--
[eq_one_or_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev padicHilbertSymbol.eq_one_or_neg_one
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ∨ padicHilbertSymbol p a b = -1 :=
  padicHilbertSymbol_eq_one_or_neg_one_path (p := p) (a := a) (b := b)

/--
[sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev padicHilbertSymbol.sq
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b ^ 2 = 1 :=
  padicHilbertSymbol_sq_path (p := p) (a := a) (b := b)

/--
[ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev padicHilbertSymbol.ne_zero
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b ≠ 0 :=
  padicHilbertSymbol_ne_zero_path (p := p) (a := a) (b := b)

/--
[eq_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev padicHilbertSymbol.eq_one_iff
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  padicHilbertSymbol p a b = 1 ↔ ∃ x y : ℚ_[p], (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y² = 1 :=
  padicHilbertSymbol_eq_one_iff_path (p := p) (a := a) (b := b)

/--
[eq_neg_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev padicHilbertSymbol.eq_neg_one_iff
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  padicHilbertSymbol p a b = -1 ↔ ¬∃ x y : ℚ_[p], (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y² = 1 :=
  padicHilbertSymbol_eq_neg_one_iff_path (p := p) (a := a) (b := b)

/--
[eq_one_or_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.eq_one_or_neg_one
  (a b : ℝˣ) :
-- imply
  realHilbertSymbol a b = 1 ∨ realHilbertSymbol a b = -1 :=
  realHilbertSymbol_eq_one_or_neg_one_path (a := a) (b := b)

/--
[sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.sq
  (a b : ℝˣ) :
-- imply
  realHilbertSymbol a b ^ 2 = 1 :=
  realHilbertSymbol_sq_path (a := a) (b := b)

/--
[ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.ne_zero
  (a b : ℝˣ) :
-- imply
  realHilbertSymbol a b ≠ 0 :=
  realHilbertSymbol_ne_zero_path (a := a) (b := b)

/--
[isSolvable_of_pos_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.isSolvable_of_pos_left
  {a b : ℝˣ}
-- given
  (h_a : (0 : ℝ) < (a : ℝ)) :
-- imply
  HilbertSymbol.IsSolvable ℝ a b :=
  realHilbertSymbol_isSolvable_of_pos_left_path (a := a) (b := b) (h_a := h_a)

/--
[isSolvable_of_pos_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.isSolvable_of_pos_right
  {a b : ℝˣ}
-- given
  (h_b : (0 : ℝ) < (b : ℝ)) :
-- imply
  HilbertSymbol.IsSolvable ℝ a b :=
  realHilbertSymbol_isSolvable_of_pos_right_path (a := a) (b := b) (h_b := h_b)

/--
[not_isSolvable_of_both_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.not_isSolvable_of_both_neg
  {a b : ℝˣ}
-- given
  (h_a : (a : ℝ) < 0)
  (h_b : (b : ℝ) < 0) :
-- imply
  ¬HilbertSymbol.IsSolvable ℝ a b :=
  realHilbertSymbol_not_isSolvable_of_both_neg_path (a := a) (b := b) (h_a := h_a) (h_b := h_b)

/--
[eq_neg_one_iff_both_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.eq_neg_one_iff_both_neg
  {a b : ℝˣ} :
-- imply
  realHilbertSymbol a b = -1 ↔ (a : ℝ) < 0 ∧ (b : ℝ) < 0 :=
  realHilbertSymbol_eq_neg_one_iff_both_neg_path (a := a) (b := b)

/--
[IsSolvable.representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.IsSolvable.representsZero
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : IsSolvable F a b) :
-- imply
  RepresentsZero F a b :=
  HilbertSymbol_IsSolvable_representsZero_path (a := a) (b := b) (h := h)

/--
[y_ne_zero_of_binary_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.y_ne_zero_of_binary_zero
  [Field F]
  [CharZero F]
  {a b : Fˣ}
  {x₀ y₀ : F}
-- given
  (h_x0 : x₀ ≠ 0)
  (h_0 : (a : F) * x₀² + (b : F) * y₀² = 0) :
-- imply
  y₀ ≠ 0 :=
  HilbertSymbol_y_ne_zero_of_binary_zero_path (a := a) (b := b) (x₀ := x₀) (y₀ := y₀) (h_x0 := h_x0) (h_0 := h_0)

/--
[binary_form_represents_all](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.binary_form_represents_all
  [Field F]
  [CharZero F]
  {a b : Fˣ}
  {x₀ y₀ c : F}
-- given
  (h_x0 : x₀ ≠ 0)
  (h_0 : (a : F) * x₀² + (b : F) * y₀² = 0) :
-- imply
  ∃ x y : F, (a : F) * x² + (b : F) * y² = c :=
  HilbertSymbol_binary_form_represents_all_path (a := a) (b := b) (x₀ := x₀) (y₀ := y₀) (c := c) (h_x0 := h_x0) (h_0 := h_0)

/--
[RepresentsZero.isSolvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.RepresentsZero.isSolvable
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : RepresentsZero F a b) :
-- imply
  IsSolvable F a b :=
  HilbertSymbol_RepresentsZero_isSolvable_path (a := a) (b := b) (h := h)

/--
[isSolvable_iff_representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.isSolvable_iff_representsZero
  [Field F]
  [CharZero F]
  {a b : Fˣ} :
-- imply
  IsSolvable F a b ↔ RepresentsZero F a b :=
  HilbertSymbol_isSolvable_iff_representsZero_path (a := a) (b := b)

/--
[IsNormFromSqrtExt.representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.IsNormFromSqrtExt.representsZero
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : IsNormFromSqrtExt F a b) :
-- imply
  RepresentsZero F a b :=
  HilbertSymbol_IsNormFromSqrtExt_representsZero_path (a := a) (b := b) (h := h)

/--
[RepresentsZero.isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.RepresentsZero.isNormFromSqrtExt
  [Field F]
  [CharZero F]
  {a b : Fˣ}
-- given
  (h : RepresentsZero F a b) :
-- imply
  IsNormFromSqrtExt F a b :=
  HilbertSymbol_RepresentsZero_isNormFromSqrtExt_path (a := a) (b := b) (h := h)

/--
[representsZero_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.representsZero_iff_isNormFromSqrtExt
  [Field F]
  [CharZero F]
  {a b : Fˣ} :
-- imply
  RepresentsZero F a b ↔ IsNormFromSqrtExt F a b :=
  HilbertSymbol_representsZero_iff_isNormFromSqrtExt_path (a := a) (b := b)

/--
[toZpDiv_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.toZpDiv_coe
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]}
-- given
  (h : ‖a‖ ≤ ‖b‖) :
-- imply
  (↑(toZpDiv h) : ℚ_[p]) = a / b :=
  HilbertSymbol_toZpDiv_coe_path (p := p) (a := a) (b := b) (h := h)

/--
[ne_zero_of_norm_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.ne_zero_of_norm_le
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]}
-- given
  (h_a : a ≠ 0)
  (h : ‖a‖ ≤ ‖b‖) :
-- imply
  b ≠ 0 :=
  HilbertSymbol_ne_zero_of_norm_le_path (p := p) (a := a) (b := b) (h_a := h_a) (h := h)

/--
[exists_max_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.exists_max_norm
  {p : ℕ} [Fact (Nat.Prime p)]
  {x y z : ℚ_[p]}
-- given
  (h_ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
-- imply
  (‖y‖ ≤ ‖x‖ ∧ ‖z‖ ≤ ‖x‖ ∧ x ≠ 0) ∨ (‖x‖ ≤ ‖y‖ ∧ ‖z‖ ≤ ‖y‖ ∧ y ≠ 0) ∨ (‖x‖ ≤ ‖z‖ ∧ ‖y‖ ≤ ‖z‖ ∧ z ≠ 0) :=
  HilbertSymbol_exists_max_norm_path (p := p) (x := x) (y := y) (z := z) (h_ne := h_ne)

/--
[primitive_of_x_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.primitive_of_x_max
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
  {x y z : ℚ_[p]}
-- given
  (h_x : x ≠ 0)
  (h_yx : ‖y‖ ≤ ‖x‖)
  (h_zx : ‖z‖ ≤ ‖x‖)
  (h_eq : z² = (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) :
-- imply
  HasPrimitiveSolution a b :=
  HilbertSymbol_primitive_of_x_max_path (p := p) (a := a) (b := b) (x := x) (y := y) (z := z) (h_x := h_x) (h_yx := h_yx) (h_zx := h_zx) (h_eq := h_eq)

/--
[primitive_of_y_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.primitive_of_y_max
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
  {x y z : ℚ_[p]}
-- given
  (h_y : y ≠ 0)
  (h_xy : ‖x‖ ≤ ‖y‖)
  (h_zy : ‖z‖ ≤ ‖y‖)
  (h_eq : z² = (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) :
-- imply
  HasPrimitiveSolution a b :=
  HilbertSymbol_primitive_of_y_max_path (p := p) (a := a) (b := b) (x := x) (y := y) (z := z) (h_y := h_y) (h_xy := h_xy) (h_zy := h_zy) (h_eq := h_eq)

/--
[primitive_of_z_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.primitive_of_z_max
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
  {x y z : ℚ_[p]}
-- given
  (h_z : z ≠ 0)
  (h_xz : ‖x‖ ≤ ‖z‖)
  (h_yz : ‖y‖ ≤ ‖z‖)
  (h_eq : z² = (a : ℚ_[p]) * x² + (b : ℚ_[p]) * y²) :
-- imply
  HasPrimitiveSolution a b :=
  HilbertSymbol_primitive_of_z_max_path (p := p) (a := a) (b := b) (x := x) (y := y) (z := z) (h_z := h_z) (h_xz := h_xz) (h_yz := h_yz) (h_eq := h_eq)

/--
[RepresentsZero.hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.RepresentsZero.hasPrimitiveSolution
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
-- given
  (h : RepresentsZero ℚ_[p] a b) :
-- imply
  HasPrimitiveSolution a b :=
  HilbertSymbol_RepresentsZero_hasPrimitiveSolution_path (p := p) (a := a) (b := b) (h := h)

/--
[HasPrimitiveSolution.representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.HasPrimitiveSolution.representsZero
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ}
-- given
  (h : HasPrimitiveSolution a b) :
-- imply
  RepresentsZero ℚ_[p] a b :=
  HilbertSymbol_HasPrimitiveSolution_representsZero_path (p := p) (a := a) (b := b) (h := h)

/--
[representsZero_iff_hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.representsZero_iff_hasPrimitiveSolution
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  RepresentsZero ℚ_[p] a b ↔ HasPrimitiveSolution a b :=
  HilbertSymbol_representsZero_iff_hasPrimitiveSolution_path (p := p) (a := a) (b := b)

/--
[lemma_10_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.lemma_10_2
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  IsSolvable ℚ_[p] a b ↔ RepresentsZero ℚ_[p] a b :=
  HilbertSymbol_lemma_10_2_path (p := p) (a := a) (b := b)

/--
[isSolvable_iff_hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.isSolvable_iff_hasPrimitiveSolution
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  IsSolvable ℚ_[p] a b ↔ HasPrimitiveSolution a b :=
  HilbertSymbol_isSolvable_iff_hasPrimitiveSolution_path (p := p) (a := a) (b := b)

/--
[isSolvable_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.isSolvable_iff_isNormFromSqrtExt
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  IsSolvable ℚ_[p] a b ↔ IsNormFromSqrtExt ℚ_[p] a b :=
  HilbertSymbol_isSolvable_iff_isNormFromSqrtExt_path (p := p) (a := a) (b := b)

/--
[hasPrimitiveSolution_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.hasPrimitiveSolution_iff_isNormFromSqrtExt
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : ℚ_[p]ˣ} :
-- imply
  HasPrimitiveSolution a b ↔ IsNormFromSqrtExt ℚ_[p] a b :=
  HilbertSymbol_hasPrimitiveSolution_iff_isNormFromSqrtExt_path (p := p) (a := a) (b := b)

/--
[hilbert_eq_one_iff_representsZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.hilbert_eq_one_iff_representsZero
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ↔ RepresentsZero ℚ_[p] a b :=
  HilbertSymbol_hilbert_eq_one_iff_representsZero_path (p := p) (a := a) (b := b)

/--
[hilbert_eq_one_iff_hasPrimitiveSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.hilbert_eq_one_iff_hasPrimitiveSolution
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ↔ HasPrimitiveSolution a b :=
  HilbertSymbol_hilbert_eq_one_iff_hasPrimitiveSolution_path (p := p) (a := a) (b := b)

/--
[hilbert_eq_one_iff_isNormFromSqrtExt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.hilbert_eq_one_iff_isNormFromSqrtExt
  {p : ℕ} [Fact (Nat.Prime p)]
  (a b : ℚ_[p]ˣ) :
-- imply
  padicHilbertSymbol p a b = 1 ↔ IsNormFromSqrtExt ℚ_[p] a b :=
  HilbertSymbol_hilbert_eq_one_iff_isNormFromSqrtExt_path (p := p) (a := a) (b := b)

/--
[hilbert_neg_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.hilbert_neg_self
  [Field F]
  [CharZero F]
  (c : Fˣ) :
-- imply
  hilbertSymbol F (-c) c = 1 :=
  hilbertSymbol_hilbert_neg_self_path (c := c)

/--
[isNormFromSqrtExt_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.isNormFromSqrtExt_mul
  [Field F]
  [CharZero F]
  {a b c : Fˣ}
-- given
  (h_a : HilbertSymbol.IsNormFromSqrtExt F a c)
  (h_b : HilbertSymbol.IsNormFromSqrtExt F b c) :
-- imply
  HilbertSymbol.IsNormFromSqrtExt F (a * b) c :=
  hilbertSymbol_isNormFromSqrtExt_mul_path (a := a) (b := b) (c := c) (h_a := h_a) (h_b := h_b)

/--
[isSolvable_mul_of_isSolvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.isSolvable_mul_of_isSolvable
  [Field F]
  [CharZero F]
  {a b c : Fˣ}
-- given
  (h_a : HilbertSymbol.IsSolvable F a c)
  (h_b : HilbertSymbol.IsSolvable F b c) :
-- imply
  HilbertSymbol.IsSolvable F (a * b) c :=
  hilbertSymbol_isSolvable_mul_of_isSolvable_path (a := a) (b := b) (c := c) (h_a := h_a) (h_b := h_b)

/--
[isSolvable_inv_of_isSolvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.isSolvable_inv_of_isSolvable
  [Field F]
  [CharZero F]
  {a c : Fˣ}
-- given
  (h : HilbertSymbol.IsSolvable F a c) :
-- imply
  HilbertSymbol.IsSolvable F a⁻¹ c :=
  hilbertSymbol_isSolvable_inv_of_isSolvable_path (a := a) (c := c) (h := h)

/--
[hilbert_mul_of_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.hilbert_mul_of_eq_one
  [Field F]
  [CharZero F]
-- given
  (a b c : Fˣ)
  (h : hilbertSymbol F a c = 1) :
-- imply
  hilbertSymbol F a c * hilbertSymbol F b c = hilbertSymbol F (a * b) c :=
  hilbertSymbol_hilbert_mul_of_eq_one_path (a := a) (b := b) (c := c) (h := h)

/--
[hilbert_self_eq_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev hilbertSymbol.hilbert_self_eq_neg_one
  [Field F]
  [CharZero F]
  (c : Fˣ) :
-- imply
  hilbertSymbol F c c = hilbertSymbol F (-1) c :=
  hilbertSymbol_hilbert_self_eq_neg_one_path (c := c)

/--
[unitZpToQp_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.unitZpToQp_coe
  {p : ℕ} [Fact (Nat.Prime p)]
  (u : ℤ_[p]ˣ) :
-- imply
  (unitZpToQp u : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) :=
  HilbertSymbol_unitZpToQp_coe_path (p := p) (u := u)

/--
[chevalley_warning_hensel_lift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.chevalley_warning_hensel_lift
  (p : ℕ)
  [Fact p.Prime]
-- given
  (h_odd : p ≠ 2)
  (u v : ℤ_[p]ˣ) :
-- imply
  ∃ (x₀ y₀ : ℤ_[p]) (z₀ : ℤ_[p]ˣ), (z₀ : ℤ_[p])² = (u : ℤ_[p]) * x₀² + (v : ℤ_[p]) * y₀² :=
  HilbertSymbol_chevalley_warning_hensel_lift_path (p := p) (h_odd := h_odd) (u := u) (v := v)

/--
[hilbert_symbol_units_eq_one_of_odd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev HilbertSymbol.hilbert_symbol_units_eq_one_of_odd
  (p : ℕ)
  [Fact p.Prime]
-- given
  (h_odd : p ≠ 2)
  (u v : ℤ_[p]ˣ) :
-- imply
  padicHilbertSymbol p (unitZpToQp u) (unitZpToQp v) = 1 :=
  HilbertSymbol_hilbert_symbol_units_eq_one_of_odd_path (p := p) (h_odd := h_odd) (u := u) (v := v)

/--
[eq_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.eq_one_iff
  {a b : ℝˣ} :
-- imply
  realHilbertSymbol a b = 1 ↔ ∃ x y : ℝ, (a : ℝ) * x² + (b : ℝ) * y² = 1 :=
  realHilbertSymbol_eq_one_iff_path (a := a) (b := b)

/--
[eq_neg_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/HilbertSymbol.lean)
-/

public abbrev realHilbertSymbol.eq_neg_one_iff
  {a b : ℝˣ} :
-- imply
  realHilbertSymbol a b = -1 ↔ ¬∃ x y : ℝ, (a : ℝ) * x² + (b : ℝ) * y² = 1 :=
  realHilbertSymbol_eq_neg_one_iff_path (a := a) (b := b)


-- created on 2026-10-23
-- updated on 2026-12-22
