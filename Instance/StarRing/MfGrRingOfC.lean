module
public import Theorem.v1.Atlas.TensorCategories.code.MultifusionSemisimple
public import Instance.Ring.MfGrRingOfC
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (M : MultifusionRingDef ι)

noncomputable section

namespace MfGrRingOfC

variable {M : MultifusionRingDef ι}

private lemma mfGrRingOfC_ext {a b : MfGrRingOfC M} (h : a.coeff = b.coeff) : a = b := by
  cases a; cases b; simp at h ⊢; exact h

instance instStarRing : StarRing (MfGrRingOfC M) where
  star a := ⟨M.mfGrStarC a.coeff⟩
  star_involutive a := by
    apply mfGrRingOfC_ext; funext k
    show M.mfGrStarC (M.mfGrStarC a.coeff) k = a.coeff k
    unfold mfGrStarC
    simp [M.star_star]
  star_mul a b := by
    apply mfGrRingOfC_ext; funext k
    change M.mfGrStarC (M.mfGrMulC a.coeff b.coeff) k =
         (M.mfGrMulC (M.mfGrStarC b.coeff) (M.mfGrStarC a.coeff)) k
    unfold mfGrStarC mfGrMulC
    simp only [map_sum, map_mul, Complex.conj_natCast]
    conv_rhs =>
      rw [← Equiv.sum_comp M.mfStarEquiv]
      arg 2; ext p; rw [← Equiv.sum_comp M.mfStarEquiv]
    simp only [mfStarEquiv, Equiv.coe_fn_mk, M.star_star]
    conv_rhs =>
      arg 2; ext j; arg 2; ext i
      rw [show M.N (M.star j) (M.star i) k = M.N i j (M.star k) from by
        rw [M.star_anti]; simp [M.star_star]]
    rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; ring
  star_add a b := by
    apply mfGrRingOfC_ext; funext k
    show M.mfGrStarC (fun k => a.coeff k + b.coeff k) k =
         M.mfGrStarC a.coeff k + M.mfGrStarC b.coeff k
    unfold mfGrStarC; simp [map_add]


end MfGrRingOfC
end
end MultifusionRingDef
