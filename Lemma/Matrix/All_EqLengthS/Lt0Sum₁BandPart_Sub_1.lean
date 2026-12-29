import Instance.LT.FunctionFin
import Def.Matrix.Function
import Lemma.Matrix.Lt0Sum.is.LtToNat_Min_AddAdd
import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
import Mathlib.Analysis.Real.Hyperreal
open Matrix Nat
open scoped Matrix


private lemma slice_length_shift
  [NeZero (d : ℕ)]
  {m n ζ : ℕ} {β : ℤ}
-- given
  (h_b : β ≥ 0) (h_bζ : β ≤ ζ) (h_m : ζ - β.toNat ≤ m) (h_n : ζ ≤ n) :
-- imply
  Slice.length (⟨0, (ζ : ℤ) - β, (d : ℤ)⟩ : Slice) m =
  Slice.length (⟨β, (ζ : ℤ), (d : ℤ)⟩ : Slice) n := by
-- proof
  let b : ℕ := β.toNat
  have hb : (b : ℤ) = β := Int.toNat_of_nonneg h_b
  have hbζ : b ≤ ζ := by
    have : (b : ℤ) ≤ (ζ : ℤ) := by simpa only [hb] using h_bζ
    exact_mod_cast this
  have hstop : (ζ : ℤ) - β = ((ζ - b : ℕ) : ℤ) := by
    rw [← hb]; exact (Nat.cast_sub hbζ).symm
  have hβz : β = (b : ℤ) := hb.symm
  have hζm' : ζ - b ≤ m := by simpa only [b] using h_m
  unfold Slice.length
  rw [hstop, hβz]
  dsimp only
  have h0' : Slice.Add_Mul_DivSub1Sign_2 m (0 : ℤ) = ((0 : ℕ) : ℤ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Nat.EqAdd_Mul_DivSub1Sign_2]
  rw [h0']
  simp only [Nat.EqAdd_Mul_DivSub1Sign_2, Int.toNat_natCast]
  simp only [Nat.min_eq_left (show ζ - b ≤ m from hζm'), Nat.min_eq_left (show ζ ≤ n from h_n)]
  rw [Nat.cast_sub hbζ]
  simp

/-- Shifting each nonempty dilated attention window to start at zero preserves its slice length. -/
@[path]
private lemma main
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  ∀ i : Fin n,
    Slice.length (⟨0, (ζ i : ℤ) - β i, (d : ℤ)⟩ : Slice) (min n (l + u - 1)) =
    Slice.length (⟨β i, (ζ i : ℤ), (d : ℤ)⟩ : Slice) n := by
-- proof
  intro β ζ i
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  have h := Matrix.LtToNat_Min_AddAdd.of.Lt0Sum (m := n) (n := n) (l := l - 1) (u := u - 1) (d := d) (i := i) (α := ℝ*) (h_sum i)
  have hl := NeZero.pos l
  have hu := NeZero.pos u
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hmod := Int.emod_nonneg ((i : ℤ) - l + 1) hd
  rw [show (i : ℤ) - ((l - 1 : ℕ) : ℤ) = (i : ℤ) - l + 1 by omega] at h
  unfold β ζ
  apply slice_length_shift <;> omega


-- created on 2026-12-17
