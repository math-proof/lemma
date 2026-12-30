module
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquares
public import Theorem.Nat.QuadraticForms.ThreeSquares
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part21
public import Abbrev.MetaMathlibExt.Type.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/ThreeSquaresLegendreRecursion.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt
private lemma r3leg_twoSq_card_eq_one {p : ℕ} [Fact (Nat.Prime p)]
    (c : ZMod p) (hc : c ≠ 0) :
    Fintype.card (r3legTwoSq p c) = Fintype.card (r3legTwoSq p 1) := by
  symm
  exact Fintype.card_congr (r3leg_twoSqEquivOne c hc)

private lemma r3leg_sum_twoSq_comp {p : ℕ} [Fact (Nat.Prime p)]
    (g : ZMod p → ZMod p) (hg : ∀ t, g t = 0 ↔ t = 0) :
    (∑ t : ZMod p, Fintype.card (r3legTwoSq p (g t))) =
      Fintype.card (r3legTwoSq p 0) +
        (p - 1) * Fintype.card (r3legTwoSq p 1) := by
  classical
  let f := fun t : ZMod p => Fintype.card (r3legTwoSq p (g t))
  have hzero : g 0 = 0 := (hg 0).mpr rfl
  have herase :
      (∑ t ∈ (Finset.univ.erase (0 : ZMod p)), f t) =
        (p - 1) * Fintype.card (r3legTwoSq p 1) := by
    calc
      (∑ t ∈ (Finset.univ.erase (0 : ZMod p)), f t) =
          ∑ _t ∈ (Finset.univ.erase (0 : ZMod p)),
            Fintype.card (r3legTwoSq p 1) := by
        apply Finset.sum_congr rfl
        intro t ht
        apply r3leg_twoSq_card_eq_one
        intro hgt
        have ht0 := (hg t).mp hgt
        exact (Finset.mem_erase.mp ht).1 ht0
      _ = (Finset.univ.erase (0 : ZMod p)).card *
          Fintype.card (r3legTwoSq p 1) := by simp
      _ = (p - 1) * Fintype.card (r3legTwoSq p 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hsplit := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : ZMod p))
  rw [herase] at hsplit
  dsimp [f] at hsplit ⊢
  rw [hzero] at hsplit
  omega

private lemma r3leg_cone_card {p : ℕ} [Fact (Nat.Prime p)] :
    Fintype.card (r3legCone p) = p ^ 2 := by
  have hcone := Fintype.card_congr (r3leg_coneSigmaEquiv (p := p))
  rw [Fintype.card_sigma,
    r3leg_sum_twoSq_comp (fun t : ZMod p => -t ^ 2) (by
      intro t
      constructor
      · intro h
        have : t ^ 2 = 0 := by simpa using congrArg Neg.neg h
        exact sq_eq_zero_iff.mp this
      · rintro rfl
        simp)] at hcone
  have hpairs := Fintype.card_congr (r3leg_twoSqSigmaEquiv (p := p))
  rw [Fintype.card_sigma,
    r3leg_sum_twoSq_comp (fun t : ZMod p => t) (fun t => Iff.rfl),
    Fintype.card_prod, ZMod.card] at hpairs
  rw [pow_two]
  omega
private lemma r3leg_iso_card {p : ℕ} [Fact (Nat.Prime p)] :
    Fintype.card (r3legIso p) = p ^ 2 - 1 := by
  rw [Fintype.card_congr (r3leg_isoConeEquiv (p := p)),
    Fintype.card_subtype_compl, r3leg_cone_card]
  have hzero :
      Fintype.card {w : r3legCone p // (w.1 : r3legModVec p) = 0} = 1 := by
    let z : r3legCone p := ⟨(0 : r3legModVec p), by simp [r3legQ]⟩
    calc
      Fintype.card {w : r3legCone p // (w.1 : r3legModVec p) = 0} =
          Fintype.card {w : r3legCone p // w = z} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun w => by
          simp [z, Subtype.ext_iff])
      _ = 1 := Fintype.card_subtype_eq z
  rw [hzero]


lemma r3leg_scaled_inc_card_of_ne {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : r3legIntVec) (hx : r3legRed p x ≠ 0) :
    (Fintype.card {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} : ℤ) =
      ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) (-r3legQ (r3legRed p x))) := by
  let z : r3legOrthCone p (r3legRed p x) :=
    ⟨(0 : r3legModVec p), by simp [r3legQ, r3legB]⟩
  have hzero :
      Fintype.card
          {w : r3legOrthCone p (r3legRed p x) // (w.1 : r3legModVec p) = 0} = 1 := by
    calc
      Fintype.card
          {w : r3legOrthCone p (r3legRed p x) // (w.1 : r3legModVec p) = 0} =
          Fintype.card {w : r3legOrthCone p (r3legRed p x) // w = z} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun w => by
          simp [z, Subtype.ext_iff])
      _ = 1 := Fintype.card_subtype_eq z
  have hcard :
      Fintype.card {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} =
        Fintype.card (r3legOrthCone p (r3legRed p x)) - 1 := by
    rw [Fintype.card_congr (r3leg_scaledIncOrthEquiv hp3 x),
      Fintype.card_subtype_compl, hzero]
  have hpos : 0 < Fintype.card (r3legOrthCone p (r3legRed p x)) :=
    Fintype.card_pos_iff.mpr ⟨z⟩
  have hcard' :
      Fintype.card {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} + 1 =
        Fintype.card (r3legOrthCone p (r3legRed p x)) := by
    omega
  have hcardz :
      (Fintype.card {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} : ℤ) + 1 =
        Fintype.card (r3legOrthCone p (r3legRed p x)) := by
    exact_mod_cast hcard'
  have horth := r3leg_orthCone_card hp3 (r3legRed p x) hx
  calc
    (Fintype.card {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} : ℤ) =
        (Fintype.card (r3legOrthCone p (r3legRed p x)) : ℤ) - 1 := by
      omega
    _ = (p : ℤ) + ((p : ℤ) - 1) *
          quadraticChar (ZMod p) (-r3legQ (r3legRed p x)) - 1 := by rw [horth]
    _ = ((p : ℤ) - 1) *
          (1 + quadraticChar (ZMod p) (-r3legQ (r3legRed p x))) := by ring

lemma r3leg_scaled_inc_card_of_eq {p : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (x : r3legIntVec) (hx : r3legRed p x = 0) :
    Fintype.card {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} = p ^ 2 - 1 := by
  let e : {w : r3legIso p // r3legInc hp3 w (r3legScale p x)} ≃ r3legIso p :=
    { toFun := fun w => w.1
      invFun := fun w => ⟨w, (r3leg_inc_scale_iff hp3 w x).mpr (by
        rw [hx]
        simp [r3legB])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, r3leg_iso_card]

end MetaMathlibExt
