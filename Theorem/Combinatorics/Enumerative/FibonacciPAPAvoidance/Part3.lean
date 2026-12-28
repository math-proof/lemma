module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.Push
public import Def.Combinatorics.Enumerative.FibonacciPAPAvoidance.Part3
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/FibonacciPAPAvoidance.lean -/
namespace MetaMathlibExt

lemma recon_val {m n : ℕ} (ρ : Equiv.Perm (Fin m)) (L : ℕ) (h : m + L = n) (x : Fin n) :
  (recon ρ L h x).val = (buildPerm m L ρ ⟨x.val, Nat.lt_of_lt_of_eq x.2 h.symm⟩).val := by
  simp only [recon, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast]
  rfl

lemma isGood_recon {m n : ℕ} (ρ : Equiv.Perm (Fin m)) (h : IsGood m ρ) (L : ℕ)
  (h' : m + L = n)
  (h₀ : L % 2 = 1) : IsGood n (recon ρ L h') := by
  subst h'
  simp only [recon, finCongr_refl]
  exact buildPerm_good ρ h h₀

lemma recon_lt {m n : ℕ} (ρ : Equiv.Perm (Fin m)) (L : ℕ) (h : m + L = n) (x : Fin n)
  (h' : x.val < m) : (recon ρ L h x).val = (ρ ⟨x.val, h'⟩).val := by
  rw [recon_val]
  exact buildPerm_lt ρ ⟨x.val, Nat.lt_of_lt_of_eq x.2 h.symm⟩ h'

lemma recon_ge {m n : ℕ} (ρ : Equiv.Perm (Fin m)) (L : ℕ) (h : m + L = n) (x : Fin n)
  (h' : m ≤ x.val) : (recon ρ L h x).val = 2*m + L - 1 - x.val := by
  rw [recon_val]
  exact buildPerm_ge ρ ⟨x.val, Nat.lt_of_lt_of_eq x.2 h.symm⟩ h'

lemma frontPerm_apply {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) (h : IsGood (N + 1) π)
  (i : Fin (π (Fin.last N)).val) (h' : i.val < N + 1) :
  (frontPerm π h i).val = (π ⟨i.val, h'⟩).val := rfl

lemma recon_front {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) (h : IsGood (N + 1) π) :
  π = recon (frontPerm π h) (N + 1 - (π (Fin.last N)).val)
    (by have := Nat.lt_succ_iff.mp (Fin.is_lt (π (Fin.last N))); omega) := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  if h' : x.val < (π (Fin.last N)).val then
    rw [recon_lt _ _ _ x h',
      frontPerm_apply π h ⟨x.val, by have := x.isLt; omega⟩ (by have := x.isLt; omega)]
  else
    have hxge : (π (Fin.last N)).val ≤ x.val := by omega
    have hcN : (π (Fin.last N)).val ≤ N := Nat.lt_succ_iff.mp (Fin.is_lt _)
    have hxN : x.val ≤ N := Nat.lt_succ_iff.mp x.isLt
    rw [recon_ge _ _ _ x hxge, block_val π h x hxge]
    omega

end MetaMathlibExt
