import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Def.Matrix_Fin.FunctionFinS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
import Lemma.Vector.All_LeGetS.et.All_ImpAll_LeGetS
import Lemma.Vector.LeSoftmaxS.is.LeGetS
import Instance.CoeOut.FunctionFinS.FunctionFin_Int
open Hyperreal (coe_lt_omega coe_neg)
open Matrix Vector
open scoped Matrix
set_option maxHeartbeats 950000


/-- The first maximizing column of a band-masked softmax has the same offset from the diagonal as the first maximum in its padded window after subtracting a row constant. -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (m : ℕ)]
  {l u d : ℕ}
  {A : ℝ ^ (n × n)}
  {B : ℝ* ^ (n × m)}
-- given
  (v : Fin n → Fin 1 → ℝ*)
  (h_d : d = l ⊓ (n - 1))
  (h_m : m = d + u ⊓ (n - 1) + 1)
  (h_B : ∀ i : Fin n, ∀ k : Fin m, B i k =
    if h : d ≤ i.val + k.val ∧ i.val + k.val < n + d then
      ↑(A i ⟨i.val + k.val - d, by omega⟩)
    else -∞) :
-- imply
  ((((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    ((B - v).argmax₁ : Fin n → ℤ) - (d : ℤ) := by
-- proof
  funext i
  let x := ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) i
  let y := (B - v) i
  let j := x.softmax.Argmax
  let k := y.Argmax
  have hx (p : Fin n) : x p =
      if -(l : ℤ) ≤ (p : ℤ) - i ∧ (p : ℤ) - i ≤ u then (A i p : ℝ*) else (A i p : ℝ*) - ∞ := by
    simp only [x, Matrix.add_apply, Matrix.mul_scalar_apply, Matrix.sub_apply,
      BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Nat.cast_one, one_dvd, and_true]
    split <;> simp
    exact (_root_.sub_eq_add_neg _ _).symm
  have hy (q : Fin m) : y q = B i q - v i 0 := rfl
  have first_softmax := All_LeGetS.et.All_ImpAll_LeGetS x.softmax
  have first_compact := All_LeGetS.et.All_ImpAll_LeGetS y
  have hxmax (p : Fin n) : x p ≤ x j :=
    (LeSoftmaxS.is.LeGetS x p j).mp (first_softmax.1 p)
  have hymax (q : Fin m) : y q ≤ y k := first_compact.1 q
  have hj : -(l : ℤ) ≤ (j : ℤ) - i ∧ (j : ℤ) - i ≤ u := by
    by_contra h
    have hle := hxmax i
    rw [hx, hx, ite_eq_right h, ite_eq_left (by omega)] at hle
    have hlt := coe_lt_omega (A i j - A i i)
    rw [Hyperreal.coe_sub] at hlt
    exact (not_lt_of_ge hle) (sub_lt_comm.mp hlt)
  have hk : d ≤ i.val + k.val ∧ i.val + k.val < n + d := by
    by_contra h
    have hle := hymax ⟨d, by rw [h_m]; omega⟩
    rw [hy, hy, sub_le_sub_iff_right, h_B, h_B, dite_eq_right h, dite_eq_left (by simp)] at hle
    have hlt := coe_lt_omega (-A i i)
    rw [coe_neg] at hlt
    simp at hle
    exact (not_lt_of_ge hle) (neg_lt.mp hlt)
  let p : Fin n := ⟨i.val + k.val - d, by omega⟩
  let q : Fin m := ⟨j.val + d - i.val, by rw [h_m, h_d]; omega⟩
  have hp : p.val + d = i.val + k.val := Nat.sub_add_cancel hk.1
  have hq : i.val + q.val = j.val + d := by unfold q; simp only; omega
  have hp' : -(l : ℤ) ≤ (p : ℤ) - i ∧ (p : ℤ) - i ≤ u := by omega
  have hq' : d ≤ i.val + q.val ∧ i.val + q.val < n + d := by omega
  have hrel : y q = x j - v i 0 := by
    rw [hy, h_B, dite_eq_left hq', hx, ite_eq_left hj]
    simp only [hq, Nat.add_sub_cancel]
  have hrel' : y k = x p - v i 0 := by
    rw [hy, h_B, dite_eq_left hk, hx, ite_eq_left hp']
  have heq : x j = x p := by
    have hle := hymax q
    rw [hrel, hrel', sub_le_sub_iff_right] at hle
    exact le_antisymm hle (hxmax p)
  have hjp : j ≤ p := first_softmax.2 p fun a =>
    (LeSoftmaxS.is.LeGetS x a p).mpr ((hxmax a).trans heq.le)
  have hkq : k ≤ q := first_compact.2 q fun a => by
    change y a ≤ y q
    rw [hrel, heq, ← hrel']
    exact hymax a
  change (j.val : ℤ) - i.val = (k.val : ℤ) - d
  omega


-- created on 2026-12-23
-- updated on 2026-12-25
