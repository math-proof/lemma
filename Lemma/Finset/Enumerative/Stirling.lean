module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.Stirling.Part4
open MetaMathlibExt


/--
[natCardOption](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma main
  [Finite α] :
-- imply
  Nat.card (Option α) = Nat.card α + 1 := by
-- proof
  let finiteType : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

/--
[cycleQuotientCount_decomposeFin_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma cycleQuotientCount_decomposeFin_zero {n : ℕ}
-- given
  (e : Equiv.Perm (Fin n)) :
-- imply
  cycleQuotientCount (Equiv.Perm.decomposeFin.symm (0, e)) =
    cycleQuotientCount e + 1 := by
-- proof
  rw [cycleQuotientCount, cycleQuotientCount,
    Nat.card_congr (decomposeFinZeroQuotientEquiv e), main]

/--
[cycleQuotientCount_decomposeFin_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma cycleQuotientCount_decomposeFin_succ {n : ℕ}
-- given
  (q : Fin n)
  (e : Equiv.Perm (Fin n)) :
-- imply
  cycleQuotientCount (Equiv.Perm.decomposeFin.symm (q.succ, e)) =
    cycleQuotientCount e :=
-- proof
  Nat.card_congr (decomposeFinQuotientEquiv q e)

/--
[card_perm_qcycle_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma card_perm_qcycle_zero
-- given
  (k : ℕ) :
-- imply
  Fintype.card {σ : Equiv.Perm (Fin 0) // cycleQuotientCount σ = k} =
    Nat.stirlingFirst 0 k := by
-- proof
  classical
  simp only [cycleQuotientCount_eq]
  have hσ (σ : Equiv.Perm (Fin 0)) : Multiset.card σ.cycleType = 0 := by
    rw [Subsingleton.elim σ 1]
    simp
  simp_rw [hσ]
  cases k <;> simp

/--
[card_perm_qcycle_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma card_perm_qcycle_succ_succ
-- given
  (n k : ℕ) :
-- imply
  Fintype.card {σ : Equiv.Perm (Fin (n + 1)) //
    cycleQuotientCount σ = k + 1} =
    n * Fintype.card {σ : Equiv.Perm (Fin n) //
      cycleQuotientCount σ = k + 1} +
    Fintype.card {σ : Equiv.Perm (Fin n) // cycleQuotientCount σ = k} := by
-- proof
  classical
  let split :
    {σ : Equiv.Perm (Fin (n + 1)) // cycleQuotientCount σ = k + 1} ≃
      {pe : Fin (n + 1) × Equiv.Perm (Fin n) //
        cycleQuotientCount (Equiv.Perm.decomposeFin.symm pe) = k + 1} :=
    Equiv.subtypeEquiv Equiv.Perm.decomposeFin (fun σ => by simp)
  have hzero (e : Equiv.Perm (Fin n)) :
    cycleQuotientCount (Equiv.Perm.decomposeFin.symm (0, e)) = k + 1 ↔
      cycleQuotientCount e = k := by
    rw [cycleQuotientCount_decomposeFin_zero]
    omega
  let zeroPart :
    {e : Equiv.Perm (Fin n) //
      cycleQuotientCount (Equiv.Perm.decomposeFin.symm (0, e)) = k + 1} ≃
      {e : Equiv.Perm (Fin n) // cycleQuotientCount e = k} :=
    Equiv.subtypeEquiv (Equiv.refl _) hzero
  have hsucc (q : Fin n) (e : Equiv.Perm (Fin n)) :
    cycleQuotientCount (Equiv.Perm.decomposeFin.symm (q.succ, e)) = k + 1 ↔
      cycleQuotientCount e = k + 1 := by
    rw [cycleQuotientCount_decomposeFin_succ]
  let succPart (q : Fin n) :
    {e : Equiv.Perm (Fin n) //
      cycleQuotientCount (Equiv.Perm.decomposeFin.symm (q.succ, e)) = k + 1} ≃
      {e : Equiv.Perm (Fin n) // cycleQuotientCount e = k + 1} :=
    Equiv.subtypeEquiv (Equiv.refl _) (hsucc q)
  rw [Fintype.card_congr split,
    Fintype.card_congr (subtypeProdEquivSigma fun pe =>
      cycleQuotientCount (Equiv.Perm.decomposeFin.symm pe) = k + 1),
    Fintype.card_sigma, Fin.sum_univ_succ, Fintype.card_congr zeroPart]
  simp_rw [Fintype.card_congr (succPart _)]
  simp [add_comm]

/--
[card_perm_qcycle_eq_stirlingFirst](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma card_perm_qcycle_eq_stirlingFirst
-- given
  (n k : ℕ) :
-- imply
  Fintype.card {σ : Equiv.Perm (Fin n) // cycleQuotientCount σ = k} =
    Nat.stirlingFirst n k := by
-- proof
  induction n generalizing k with
  | zero => exact card_perm_qcycle_zero k
  | succ n ih =>
    cases k with
    | zero =>
      rw [show Nat.stirlingFirst (n + 1) 0 = 0 by simp]
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun σ => by
        refine (Nat.ne_of_gt ?_) σ.2
        rw [cycleQuotientCount]
        let _ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ.1)) :=
          ⟨Quotient.mk _ 0⟩
        exact Nat.card_pos⟩
    | succ k =>
      rw [card_perm_qcycle_succ_succ, ih, ih, Nat.stirlingFirst_succ_succ]

/--
[card_perm_cycleCount_eq_stirlingFirst](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
private lemma card_perm_cycleCount_eq_stirlingFirst_aux
-- given
  (n k : ℕ) :
-- imply
  Fintype.card {σ : Equiv.Perm (Fin n) //
    Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ) = k} =
    Nat.stirlingFirst n k := by
-- proof
  simpa only [cycleQuotientCount_eq] using card_perm_qcycle_eq_stirlingFirst n k

public alias card_perm_cycleCount_eq_stirlingFirst :=
  card_perm_cycleCount_eq_stirlingFirst_aux

/--
[cycleQuotientCount_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Stirling.lean)
-/
@[path]
private lemma cycleQuotientCount_eq_eq
  [Fintype α] [DecidableEq α]
  {σ : Equiv.Perm α} :
-- imply
  cycleQuotientCount σ =
    Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ) := by
-- proof
  apply MetaMathlibExt.cycleQuotientCount_eq σ


-- created on 2026-10-20
-- updated on 2026-12-10
