module
public import Lemma.Fin.RothKroneckerEncode.eq.Add_Mul_RothKroneckerEncode
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {m D : ℕ}
  {i j : Fin m → ℕ}
-- given
  (h₀ : D > 1)
  (h₁ : ∀ h : Fin m, i[h] < D)
  (h₂ : ∀ h : Fin m, j[h] < D)
  (h₃ : rothKroneckerEncode D i = rothKroneckerEncode D j) :
-- imply
  i = j := by
-- proof
  revert D i j h₀ h₁ h₂ h₃
  induction m with
  | zero =>
    intro D _ _ _ _ _ _
    funext h
    exact Fin.elim0 h
  | succ m ih =>
    intro D i j h₀ h₁ h₂ h₃
    rw [RothKroneckerEncode.eq.Add_Mul_RothKroneckerEncode,
      RothKroneckerEncode.eq.Add_Mul_RothKroneckerEncode] at h₃
    have hzero : i[0] = j[0] := by
      have hmod := congrArg (fun n ↦ n % D) h₃
      simp only [Nat.add_mul_mod_self_left] at hmod
      have hmod' : i[0] % D = j[0] % D := hmod
      have h1 : i[0] < D := h₁ 0
      have h2 : j[0] < D := h₂ 0
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
    have htailEq : rothKroneckerEncode D (fun (h : Fin m) ↦ i[h.succ]) =
        rothKroneckerEncode D (fun (h : Fin m) ↦ j[h.succ]) := by
      have h₃' : i[0] + D * rothKroneckerEncode D (fun (h : Fin m) ↦ i[h.succ]) =
          j[0] + D * rothKroneckerEncode D (fun (h : Fin m) ↦ j[h.succ]) := h₃
      rw [hzero] at h₃'
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt h₀) (Nat.add_left_cancel h₃')
    have htail : (fun (h : Fin m) ↦ i[h.succ]) = fun (h : Fin m) ↦ j[h.succ] :=
      ih h₀ (fun (h : Fin m) ↦ h₁ h.succ) (fun (h : Fin m) ↦ h₂ h.succ) htailEq
    funext h
    refine Fin.cases hzero (fun t ↦ ?_) h
    exact congrFun htail t


-- created on 2026-10-21
-- updated on 2026-12-19
