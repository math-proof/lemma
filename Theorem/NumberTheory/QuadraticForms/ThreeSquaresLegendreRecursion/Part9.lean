module
import all Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part8
import all Def.NumberTheory.QuadraticForms.ThreeSquares
import all Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion
import all Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part9
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquares
public import Theorem.Nat.QuadraticForms.ThreeSquares
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part9


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/ThreeSquaresLegendreRecursion.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt
private lemma r3leg_coord_mem (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ)) :
    a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rw [Finset.mem_Icc]
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have ha : a ^ 2 ≤ (n : ℤ) := by omega
  have hpos := Int.le_self_sq a
  have hneg := Int.le_self_sq (-a)
  rw [show (-a) ^ 2 = a ^ 2 by ring] at hneg
  omega

private lemma r3leg_mem_rep {n : ℕ} {x : r3legIntVec} :
    x ∈ r3legRep n ↔ r3legQ x = (n : ℤ) := by
  rw [r3legRep, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_product, Finset.mem_product]
    have h₁ := r3leg_coord_mem n x.1.1 x.1.2 x.2 h
    have h₂ := r3leg_coord_mem n x.1.2 x.1.1 x.2 (by
      dsimp [r3legQ] at h ⊢
      linear_combination h)
    have h₃ := r3leg_coord_mem n x.2 x.1.1 x.1.2 (by
      dsimp [r3legQ] at h ⊢
      linear_combination h)
    exact ⟨⟨h₁, h₂⟩, h₃⟩

private lemma r3leg_rep_card (n : ℕ) :
    (r3legRep n).card = Nat.threeSquareRepresentationCount n := by
  rfl

private lemma r3leg_mem_imageRep {p n : ℕ} {π : Quaternion ℤ} {y : r3legIntVec} :
    y ∈ r3legImageRep p n π ↔
      r3legQ y = (p ^ 2 * n : ℕ) ∧
      r3legVecDvd ((p : ℤ) ^ 2) (r3legPhi (star π) y) := by
  classical
  rw [r3legImageRep, Finset.mem_filter, r3leg_mem_rep]


lemma r3leg_imageRep_card {p n : ℕ} [Fact (Nat.Prime p)]
    (π : Quaternion ℤ) (hnorm : Quaternion.normSq π = p) :
    (r3legImageRep p n π).card = Nat.threeSquareRepresentationCount n := by
  rw [← r3leg_rep_card]
  symm
  refine Finset.card_bij (fun x _ => r3legPhi π x) ?_ ?_ ?_
  · intro x hx
    rw [r3leg_mem_imageRep]
    have hxq := r3leg_mem_rep.mp hx
    constructor
    · rw [r3leg_q_phi, hnorm, hxq]
      push_cast
      ring
    · rw [r3leg_phi_phi_star, hnorm]
      simp [r3legVecDvd, r3legScale]
  · intro x₁ _ x₂ _ h
    apply r3leg_phi_injective π (by rw [hnorm]; exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
    exact h
  · intro y hy
    rw [r3leg_mem_imageRep] at hy
    let x := r3legVecDiv (r3legPhi (star π) y) ((p : ℤ) ^ 2)
    have hscale : r3legScale ((p : ℤ) ^ 2) x = r3legPhi (star π) y := by
      exact r3leg_scale_vecDiv hy.2
    have happly := congrArg (r3legPhi π) hscale
    rw [r3leg_phi_scale, r3leg_phi_star_phi, hnorm] at happly
    have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by
      exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
    have hphi : r3legPhi π x = y := r3leg_scale_left_cancel hp2 happly
    have hxq : r3legQ x = (n : ℤ) := by
      have hq := r3leg_q_phi π x
      rw [hphi, hnorm, hy.1] at hq
      push_cast at hq
      have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
      nlinarith
    refine ⟨x, r3leg_mem_rep.mpr hxq, hphi⟩

end MetaMathlibExt
