module
import all Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part20
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquares
public import Theorem.Nat.QuadraticForms.ThreeSquares
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Instance.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion
public import Abbrev.MetaMathlibExt.Type.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/ThreeSquaresLegendreRecursion.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt
private lemma r3leg_smul_right_injective {p : ℕ} [Fact (Nat.Prime p)]
    (v : r3legModVec p) (hv : v ≠ 0) :
    Function.Injective (fun c : ZMod p => c • v) := by
  intro a b hab
  rcases v with ⟨⟨x, y⟩, z⟩
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := by
        intro hz
        apply hv
        simp [hx, hy, hz]
      have h := congrArg (fun w : r3legModVec p => w.2) hab
      exact mul_right_cancel₀ hz (by simpa using h)
    · have h := congrArg (fun w : r3legModVec p => w.1.2) hab
      exact mul_right_cancel₀ hy (by simpa using h)
  · have h := congrArg (fun w : r3legModVec p => w.1.1) hab
    exact mul_right_cancel₀ hx (by simpa using h)

private lemma r3leg_primitiveUnitMap_injective {p n : ℕ} [Fact (Nat.Prime p)]
  (hp3 : 3 ≤ p) (y : r3legIntVec) (hyq : r3legQ y = (p ^ 2 * n : ℕ))
  (hyne : r3legRed p y ≠ 0) :
  Function.Injective (r3leg_primitiveUnitMap hp3 y hyq hyne) := by
  intro u v huv
  apply Units.ext
  apply r3leg_smul_right_injective (r3legRed p y) hyne
  have h := congrArg
    (fun w : {w : r3legIso p // r3legInc hp3 w y} => (w.1.1 : r3legModVec p)) huv
  exact h


lemma r3leg_primitiveUnitMap_surjective {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : r3legIntVec) (hyq : r3legQ y = (p ^ 2 * n : ℕ))
    (hyne : r3legRed p y ≠ 0) :
    Function.Surjective (r3leg_primitiveUnitMap hp3 y hyq hyne) := by
  intro w
  obtain ⟨κ, hκ, hyred⟩ := (r3leg_inc_primitive_iff hp3 w.1 y hyq hyne).mp w.2
  let u : (ZMod p)ˣ := Units.mk0 κ hκ
  refine ⟨u⁻¹, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) • r3legRed p y = (w.1.1 : r3legModVec p)
  change r3legRed p y = (u : ZMod p) • (w.1.1 : r3legModVec p) at hyred
  rw [hyred, smul_smul, Units.inv_mul, one_smul]

lemma r3leg_primitive_inc_card {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (y : r3legIntVec) (hyq : r3legQ y = (p ^ 2 * n : ℕ))
    (hyne : r3legRed p y ≠ 0) :
    Fintype.card {w : r3legIso p // r3legInc hp3 w y} = p - 1 := by
  let e := Equiv.ofBijective (r3leg_primitiveUnitMap hp3 y hyq hyne)
    ⟨r3leg_primitiveUnitMap_injective hp3 y hyq hyne,
      r3leg_primitiveUnitMap_surjective hp3 y hyq hyne⟩
  calc
    Fintype.card {w : r3legIso p // r3legInc hp3 w y} =
        Fintype.card (ZMod p)ˣ := (Fintype.card_congr e).symm
    _ = p - 1 := by rw [Fintype.card_units, ZMod.card]

lemma r3leg_b_comm {R : Type*} [CommSemiring R] (x y : (R × R) × R) :
    r3legB x y = r3legB y x := by
  simp [r3legB]
  ring

end MetaMathlibExt
