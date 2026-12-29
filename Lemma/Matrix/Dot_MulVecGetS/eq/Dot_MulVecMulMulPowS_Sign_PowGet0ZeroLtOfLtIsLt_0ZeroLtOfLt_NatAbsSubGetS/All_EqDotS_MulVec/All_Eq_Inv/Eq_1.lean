import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Matrix.EqMul.All_EqDotS_MulVec.Eq_1
open Fin Matrix
open scoped Matrix
set_option maxHeartbeats 800000


/--
The score between two tokens of a 3D rotation schedule depends only on the coordinate gaps:
it is the rotated dot product with the relative rotation, which decomposes into the signed
powers of the axis-wise embeddings evaluated at the absolute gap along each axis.
-/
@[path]
private lemma main
  [ExpField α]
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» «d^{\color{magenta} z}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → α}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → α}
  {«τ^{\color{magenta} z}» : Fin «d^{\color{magenta} z}» → α}
  {ℛ : (Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») → α) →
    α ^ («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))}
  {r c z : Fin n → Fin n}
-- given
  (hzero : ℛ 0 = 1)
  (hneg : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (hdot : ∀ φ ψ q k,
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k = q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))
  (i j : Fin n) :
-- imply
  let R (a b c : Fin n) :=
    ℛ ((a : α) • «τ^{\color{magenta} r}» ++ (b : α) • «τ^{\color{magenta} c}» ++ (c : α) • «τ^{\color{magenta} z}»)
  R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j] =
    Q[i] ⬝ᵥ
      ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
      (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
      ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j] := by
-- proof
  intro R
  have happ : ∀ {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (i : Fin (m + n)),
      (a ++ b) i = i.append a b := fun {m n} a b i => rfl
  let d : ℕ := «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»
  let θ (t : Fin n) : Fin d → α :=
    (r[t] : α) • «τ^{\color{magenta} r}» ++ (c[t] : α) • «τ^{\color{magenta} c}» ++ (z[t] : α) • «τ^{\color{magenta} z}»
  have hpow (δ : ℤ) (u : Fin «d^{\color{magenta} r}» → α) (v : Fin «d^{\color{magenta} c}» → α) (w : Fin «d^{\color{magenta} z}» → α) :
    ℛ ((δ.natAbs : α) • u ++ (δ.natAbs : α) • v ++ (δ.natAbs : α) • w) ^ δ.sign =
      ℛ ((δ : α) • u ++ (δ : α) • v ++ (δ : α) • w) := by
    if hδ : δ = 0 then
      subst hδ
      change Matrix.signPow _ 0 = _
      rw [Matrix.signPow]
      have hz : (0 : Fin «d^{\color{magenta} r}» → α) ++ (0 : Fin «d^{\color{magenta} c}» → α) ++ (0 : Fin «d^{\color{magenta} z}» → α) = 0 := by
        funext t
        refine Fin.addCases (fun a => ?_) (fun a => ?_) t
        · refine Fin.addCases (fun b => ?_) (fun b => ?_) a <;> simp [Fin.append, happ]
        · simp [Fin.append, happ]
      simp [hz, hzero]
    else if hδ : δ < 0 then
      have hs : δ.sign = -1 := Int.sign_eq_neg_one_of_neg hδ
      have hnegAbs : (δ : α) = - (δ.natAbs : α) := by
        rw [← Int.sign_mul_natAbs δ, hs]
        simp
      rw [hs]
      change Matrix.signPow _ (-1) = _
      rw [Matrix.signPow, ite_eq_right (by omega : ¬ 0 ≤ (-1 : ℤ))]
      simp only [Int.neg_neg, Int.toNat_one, pow_one]
      have hφ := hneg ((δ.natAbs : α) • u ++ (δ.natAbs : α) • v ++ (δ.natAbs : α) • w)
      rw [hφ.symm]
      congr 1
      funext t
      refine Fin.addCases (fun a => ?_) (fun a => ?_) t
      ·
        refine Fin.addCases (fun b => ?_) (fun b => ?_) a
        · rw [Pi.neg_apply, happ, Fin.append_left, happ, Fin.append_left, happ, Fin.append_left,
            happ, Fin.append_left, hnegAbs, neg_smul, ← Pi.neg_apply]
        · rw [Pi.neg_apply, happ, Fin.append_left, happ, Fin.append_right, happ, Fin.append_left,
            happ, Fin.append_right, hnegAbs, neg_smul, ← Pi.neg_apply]
      · rw [Pi.neg_apply, happ, Fin.append_right, happ, Fin.append_right, hnegAbs, neg_smul,
          ← Pi.neg_apply]
    else
      have hpos : 0 < δ := by omega
      have hs : δ.sign = 1 := Int.sign_eq_one_of_pos hpos
      have hposAbs : (δ : α) = (δ.natAbs : α) := by
        rw [← Int.sign_mul_natAbs δ, hs]
        simp
      rw [hs, hposAbs]
      change Matrix.signPow _ 1 = _
      rw [Matrix.signPow]
      simp
  have hRe :
    ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
    (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
    ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) =
    ℛ (θ j - θ i) := by
    have hgap :
      θ j - θ i =
        ((r[j] : ℤ) - r[i] : α) • «τ^{\color{magenta} r}» ++ (0 : Fin «d^{\color{magenta} c}» → α) ++
        (0 : Fin «d^{\color{magenta} z}» → α) +
        ((0 : Fin «d^{\color{magenta} r}» → α) ++ ((c[j] : ℤ) - c[i] : α) • «τ^{\color{magenta} c}» ++
        (0 : Fin «d^{\color{magenta} z}» → α)) +
        ((0 : Fin «d^{\color{magenta} r}» → α) ++ (0 : Fin «d^{\color{magenta} c}» → α) ++
        ((z[j] : ℤ) - z[i] : α) • «τ^{\color{magenta} z}») := by
      funext t
      refine Fin.addCases (fun a => ?_) (fun a => ?_) t
      ·
        refine Fin.addCases (fun b => ?_) (fun b => ?_) a
        · simp [θ, happ, Fin.append_left, Pi.sub_apply, Pi.add_apply, sub_smul]
        · simp [θ, happ, Fin.append_left, Fin.append_right, Pi.sub_apply, Pi.add_apply, sub_smul]
      · simp [θ, happ, Fin.append_right, Pi.sub_apply, Pi.add_apply, sub_smul]
    have hadd (φ ψ ξ : Fin d → α) : ℛ φ * ℛ ψ * ℛ ξ = ℛ (φ + ψ + ξ) := by
      rw [EqMul.All_EqDotS_MulVec.Eq_1 hzero hdot φ ψ,
        EqMul.All_EqDotS_MulVec.Eq_1 hzero hdot (φ + ψ) ξ]
    have hrow :
      ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^
        ((r[j] : ℤ) - r[i]).sign) =
        ℛ (((r[j] : ℤ) - r[i] : α) • «τ^{\color{magenta} r}» ++ (0 : Fin «d^{\color{magenta} c}» → α) ++
        (0 : Fin «d^{\color{magenta} z}» → α)) := by
      simp only [R, GetElem.getElem, Nat.cast_zero, zero_smul]
      have h0c : (0 : Fin «d^{\color{magenta} c}» → α) =
          ((((r[j] : ℤ) - r[i]).natAbs : α) • (0 : Fin «d^{\color{magenta} c}» → α)) := by rw [smul_zero]
      have h0z : (0 : Fin «d^{\color{magenta} z}» → α) =
          ((((r[j] : ℤ) - r[i]).natAbs : α) • (0 : Fin «d^{\color{magenta} z}» → α)) := by rw [smul_zero]
      rw [h0c, h0z]
      simpa [smul_zero] using
        hpow ((r[j] : ℤ) - r[i]) «τ^{\color{magenta} r}»
          (0 : Fin «d^{\color{magenta} c}» → α) (0 : Fin «d^{\color{magenta} z}» → α)
    have hcol :
      ((R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^
        ((c[j] : ℤ) - c[i]).sign) =
        ℛ ((0 : Fin «d^{\color{magenta} r}» → α) ++ ((c[j] : ℤ) - c[i] : α) • «τ^{\color{magenta} c}» ++
        (0 : Fin «d^{\color{magenta} z}» → α)) := by
      simp only [R, GetElem.getElem, Nat.cast_zero, zero_smul]
      have h0r : (0 : Fin «d^{\color{magenta} r}» → α) =
          ((((c[j] : ℤ) - c[i]).natAbs : α) • (0 : Fin «d^{\color{magenta} r}» → α)) := by rw [smul_zero]
      have h0z : (0 : Fin «d^{\color{magenta} z}» → α) =
          ((((c[j] : ℤ) - c[i]).natAbs : α) • (0 : Fin «d^{\color{magenta} z}» → α)) := by rw [smul_zero]
      rw [h0r, h0z]
      simpa [smul_zero] using
        hpow ((c[j] : ℤ) - c[i]) (0 : Fin «d^{\color{magenta} r}» → α)
          «τ^{\color{magenta} c}» (0 : Fin «d^{\color{magenta} z}» → α)
    have hdep :
      (((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^
        ((z[j] : ℤ) - z[i]).sign) =
        ℛ ((0 : Fin «d^{\color{magenta} r}» → α) ++ (0 : Fin «d^{\color{magenta} c}» → α) ++
        ((z[j] : ℤ) - z[i] : α) • «τ^{\color{magenta} z}») := by
      simp only [R, GetElem.getElem, Nat.cast_zero, zero_smul]
      have h0r : (0 : Fin «d^{\color{magenta} r}» → α) =
          ((((z[j] : ℤ) - z[i]).natAbs : α) • (0 : Fin «d^{\color{magenta} r}» → α)) := by rw [smul_zero]
      have h0c : (0 : Fin «d^{\color{magenta} c}» → α) =
          ((((z[j] : ℤ) - z[i]).natAbs : α) • (0 : Fin «d^{\color{magenta} c}» → α)) := by rw [smul_zero]
      rw [h0r, h0c]
      simpa [smul_zero] using
        hpow ((z[j] : ℤ) - z[i]) (0 : Fin «d^{\color{magenta} r}» → α)
          (0 : Fin «d^{\color{magenta} c}» → α) «τ^{\color{magenta} z}»
    rw [hrow, hcol, hdep, hadd, hgap.symm]
  have hR (t : Fin n) : R[r[t]][c[t]][z[t]] = ℛ (θ t) := by
    simp [R, θ]
  rw [hR i, hR j]
  rw [hRe]
  simpa [GetElem.fin] using hdot (θ i) (θ j) Q[i] K[j]


-- created on 2026-12-13
