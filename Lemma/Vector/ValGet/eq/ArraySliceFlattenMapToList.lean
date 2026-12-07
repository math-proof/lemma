import Lemma.Vector.ValGet.eq.ValArraySliceFlatten
import Lemma.Vector.ValArraySlice.eq.ArraySliceVal
open Vector


@[path]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m)
  (i : Fin m) :
-- imply
  v[i].val = (v.toList.map List.Vector.toList).flatten.array_slice (i * n) n := by
-- proof
  rw [ValGet.eq.ValArraySliceFlatten v i]
  rw [ValArraySlice.eq.ArraySliceVal]
  rfl

@[path]
private lemma Fun
-- given
  (v : Fin m → Fin n → α)
  (i : Fin m) :
-- imply
  v[i].val = ((List.ofFn v).map Function.val).flatten.array_slice (i * n) n := by
-- proof
  have h_flat : v.flatten.val = ((List.ofFn v).map Function.val).flatten := by
    simp only [Function.val]
    rw [List.map_ofFn]
    rw [List.ofFn_mul]
    congr 1
    rw [List.ofFn_inj]
    funext a
    simp only [Function.val, Function.comp_def]
    rw [List.ofFn_inj]
    funext j
    have hk : (⟨↑a * n + ↑j, by
        have := a.isLt
        have := j.isLt
        nlinarith⟩ : Fin (m * n)) = finProdFinEquiv (a, j) := by
      apply Fin.ext
      simp [finProdFinEquiv]
      ring
    simp only [Function.flatten, hk, Equiv.symm_apply_apply]
  rw [ValGet.eq.ValArraySliceFlatten.fun v i]
  rw [ValArraySlice.eq.ArraySliceVal.fun]
  rw [h_flat]


-- created on 2025-05-27
-- updated on 2026-12-07
