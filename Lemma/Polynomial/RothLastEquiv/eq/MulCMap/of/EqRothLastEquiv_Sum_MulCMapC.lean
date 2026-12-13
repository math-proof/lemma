module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Syntax.LinearAlgebra.Matrix.Pow
public import Theorem.Polynomial.CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Polynomial Nat
set_option maxHeartbeats 800000


/--
[rothHasseDet_lastEquiv_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {P : MvPolynomial (Fin (n + 1)) ℚ}
  {f : Fin k → MvPolynomial (Fin n) ℚ}
  {g : Fin k → ℚ[X]}
-- given
  (hP : rothLastEquiv ℚ n P =
    ∑ j : Fin k, C f[j] * map MvPolynomial.C g[j])
  (v : Fin k → RothMvIndex n) :
-- imply
  rothLastEquiv ℚ n
    (rothHasseDet P
      (fun (s : Fin k) ↦ rothLastIndex v[s] 0)
      (fun (t : Fin k) ↦ rothLastIndex 0 t.val)) =
    C (Matrix.det fun (s j : Fin k) ↦ rothMvHasse v[s] f[j]) * map MvPolynomial.C
      (Matrix.det fun (t j : Fin k) ↦ hasseDeriv t.val g[j]) := by
-- proof
  classical
  let V : MvPolynomial (Fin n) ℚ ^ [k, k] :=
    fun s j ↦ rothMvHasse v[s] f[j]
  let H : ℚ[X] ^ [k, k] :=
    fun t j ↦ hasseDeriv t.val g[j]
  let B : MvPolynomial (Fin (n + 1)) ℚ ^ [k, k] :=
    fun s t ↦ rothMvHasse
      (rothLastIndex v[s] 0 + rothLastIndex 0 t.val) P
  let A : Polynomial (MvPolynomial (Fin n) ℚ) ^ [k, k] :=
    fun s t ↦ rothLastEquiv ℚ n
      (rothMvHasse (rothLastIndex v[s] t.val) P)
  let VC : Polynomial (MvPolynomial (Fin n) ℚ) ^ [k, k] :=
    fun s j ↦ C (V s j)
  let HC : Polynomial (MvPolynomial (Fin n) ℚ) ^ [k, k] :=
    fun j t ↦ map MvPolynomial.C (H t j)
  have hA : A = VC * HC := by
    funext s t
    rw [Matrix.mul_apply]
    dsimp [A, VC, HC, V, H]
    ext b l
    rw [CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex,
      finsetSum_coeff]
    simp only [coeff_C_mul, hasseDeriv_coeff]
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_map]
    rw [← MvPolynomial.C_eq_coe_nat, ← MvPolynomial.smul_eq_C_mul]
    simp only [mvHasse_coeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hf : f[j] * MvPolynomial.C (g[j].coeff (b + t.val)) =
      g[j].coeff (b + t.val) • f[j] := by
      rw [MvPolynomial.smul_eq_C_mul]
      ring
    rw [hf, MvPolynomial.coeff_smul]
    have hcoeff (Q : MvPolynomial (Fin n) ℚ) (c : ℚ) :
      (Q * MvPolynomial.C c).coeff l = Q.coeff l * c := by
      rw [mul_comm Q, MvPolynomial.coeff_C_mul, mul_comm]
    rw [hcoeff, mvHasse_coeff, hasseDeriv_coeff]
    simp only [smul_eq_mul, instGetElemFinNat]
    ac_rfl
  have hleft : rothLastEquiv ℚ n
    (rothHasseDet P
      (fun s ↦ rothLastIndex v[s] 0)
      (fun t ↦ rothLastIndex 0 t.val)) = A.det := by
    unfold rothHasseDet
    change rothLastEquiv ℚ n B.det = A.det
    calc
      _ = ((rothLastEquiv ℚ n).toRingHom.mapMatrix B).det :=
        RingHom.map_det (rothLastEquiv ℚ n).toRingHom B
      _ = A.det := by
        congr 1
        funext s t
        change rothLastEquiv ℚ n
          (rothMvHasse (rothLastIndex v[s] 0 + rothLastIndex 0 t.val) P) =
          rothLastEquiv ℚ n (rothMvHasse (rothLastIndex v[s] t.val) P)
        rw [← lastIndex_add]
        simp
  rw [hleft, hA, Matrix.det_mul]
  have hVC : VC.det = C V.det := by
    have hmatrix : VC = V.map C := by
      funext s j
      rfl
    rw [hmatrix]
    exact (RingHom.map_det
      (C : MvPolynomial (Fin n) ℚ →+* Polynomial (MvPolynomial (Fin n) ℚ)) V).symm
  have hHC : HC.det = map MvPolynomial.C H.det := by
    let F : ℚ[X] →+* Polynomial (MvPolynomial (Fin n) ℚ) :=
      mapRingHom MvPolynomial.C
    have hmatrix : HC = F.mapMatrix H.transpose := by
      ext j t
      rfl
    have hmapMatrix : F.mapMatrix H.transpose = H.transpose.map F := by
      rfl
    calc
      _ = (F.mapMatrix H.transpose).det := congrArg Matrix.det hmatrix
      _ = (H.transpose.map F).det := congrArg Matrix.det hmapMatrix
      _ = F H.transpose.det := (RingHom.map_det F H.transpose).symm
      _ = F H.det := by rw [Matrix.det_transpose]
      _ = map MvPolynomial.C H.det := rfl
  rw [hVC, hHC]


-- created on 2026-10-21
-- updated on 2026-12-14
