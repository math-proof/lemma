module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
open IntermediateField Polynomial Module


public abbrev Matrix.charpoly_blockDiagonal_const
  {K : Type u}
  {L : Type v}
  [CommRing K]
  [CommRing L]
  [Algebra K L]
  [CommRing R]
  [DecidableEq n]
  [Fintype n]
  [DecidableEq m]
  [Fintype m]
  {M : Matrix n n R} :
-- imply
  (Matrix.blockDiagonal (fun _ : m => M)).charpoly = M.charpoly ^ Fintype.card m := by
-- proof
  simp only [Matrix.charpoly]
  suffices h : Matrix.charmatrix (Matrix.blockDiagonal (fun _ : m => M)) =
    Matrix.blockDiagonal (fun _ : m => M.charmatrix) by
    rw [h, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ]
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [Matrix.charmatrix, Matrix.blockDiagonal, Matrix.of_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

/--
[Matrix.charpoly_blockDiagonal_const](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/TraceNorm.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [DecidableEq n]
  [Fintype n]
  [DecidableEq m]
  [Fintype m]
  {K : Type u} {L : Type v} [CommRing K] [CommRing L] [Algebra K L]
  {M : Matrix n n R} :
-- imply
  (Matrix.blockDiagonal (fun _ : m => M)).charpoly = M.charpoly ^ Fintype.card m :=
-- proof
  Matrix.charpoly_blockDiagonal_const (K := K) (L := L) (M := M)

set_option maxHeartbeats 400000 in
public abbrev charpoly_lmul_eq_minpoly_pow
  {K : Type u}
  {L : Type v}
  [Field K]
  [Field L]
  [Algebra K L]
  [FiniteDimensional K L]
  {α : L}
-- given
  (hα_int : IsIntegral K α) :
-- imply
  (Algebra.lmul K L α).charpoly = minpoly K α ^ (finrank K L / finrank K K⟮α⟯) := by
-- proof
  let pb := adjoin.powerBasis hα_int
  have : FiniteDimensional (↥K⟮α⟯) L := finiteDimensional_right K⟮α⟯
  have : FiniteDimensional K (↥K⟮α⟯) := pb.finite
  let bKL := Module.finBasis (↥K⟮α⟯) L
  have hα_eq : α = algebraMap (↥K⟮α⟯) L (AdjoinSimple.gen K α) := by simp
  have h_mat : (LinearMap.toMatrix (pb.basis.smulTower bKL) (pb.basis.smulTower bKL)
    (LinearMap.mulLeft K α)) =
    Matrix.blockDiagonal
      (fun _ => Algebra.leftMulMatrix pb.basis (AdjoinSimple.gen K α)) := by
    rw [Algebra.toMatrix_lmul_eq]
    show Algebra.leftMulMatrix (pb.basis.smulTower bKL) α = _
    exact (congrArg (fun x : L => Algebra.leftMulMatrix (pb.basis.smulTower bKL) x) hα_eq).trans
      (Algebra.smulTower_leftMulMatrix_algebraMap pb.basis bKL _)
  have h_charpoly : (Algebra.lmul K L α).charpoly =
    (Matrix.blockDiagonal (fun _ : Fin (finrank (↥K⟮α⟯) L) =>
      Algebra.leftMulMatrix pb.basis (AdjoinSimple.gen K α))).charpoly := by
    change (LinearMap.mulLeft K α).charpoly = _
    rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft K α) (pb.basis.smulTower bKL), h_mat]
  rw [h_charpoly, Matrix.charpoly_blockDiagonal_const (K := K) (L := L), Fintype.card_fin]
  have h_minpoly : (Algebra.leftMulMatrix pb.basis (AdjoinSimple.gen K α)).charpoly =
    minpoly K α := by
    rw [show AdjoinSimple.gen K α = pb.gen from (adjoin.powerBasis_gen hα_int).symm,
      charpoly_leftMulMatrix]
    exact minpoly_gen K α
  rw [h_minpoly]
  congr 1
  exact (Nat.div_eq_of_eq_mul_right finrank_pos
    (finrank_mul_finrank K (↥K⟮α⟯) L).symm).symm

/--
[charpoly_lmul_eq_minpoly_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/TraceNorm.lean)
-/
@[path]
private lemma left
  {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {α : L}
-- given
  (hα_int : IsIntegral K α) :
-- imply
  (Algebra.lmul K L α).charpoly = minpoly K α ^ (finrank K L / finrank K K⟮α⟯) :=
-- proof
  charpoly_lmul_eq_minpoly_pow hα_int


-- created on 2026-10-23
-- updated on 2026-12-13
