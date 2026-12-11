import Def.Data.Tensor.Eye


@[path]
private lemma main
  [AddMonoidWithOne α] [CharZero α] :
-- imply
  [i < n] [j < n] (KroneckerDelta i j) = Tensor.eye (α := α) n := by
-- proof
  unfold Tensor.eye
  rfl

@[path]
private lemma ndarray
  [AddMonoidWithOne α] [CharZero α] :
-- imply
  [i : n] [j : n] (↑(KroneckerDelta i j) : NDArray α []) = NDArray.eye (α := α) n := by
-- proof
  apply ndarray_data_injective
  funext k
  simp only [NDArray.Stack, NDArray.eye, Nat.cast, NatCast.natCast,
    List.prod_cons, List.prod_nil, Nat.mul_one, Nat.div_one]
  have hprod : [n, n].prod = n * n := by simp [List.prod_cons, List.prod_nil]
  have hklt : k.val < n * n := by simpa [List.prod_cons, List.prod_nil] using k.isLt
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    simp at hklt
  have hkval : (Fin.cast hprod k).val = k.val := rfl
  rw [finProdFinEquiv_symm_apply]
  have h_i : (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hklt⟩ : Fin n) =
      (Fin.cast hprod k).divNat := by
    apply Fin.ext
    change k.val / n = (Fin.cast hprod k).val / n
    rw [hkval]
  have h_j : (⟨k.val % n, Nat.mod_lt _ hn⟩ : Fin n) = (Fin.cast hprod k).modNat := by
    apply Fin.ext
    change k.val % n = (Fin.cast hprod k).val % n
    rw [hkval]
  rw [h_i, h_j]
  rfl


-- created on 2018-04-16
-- updated on 2026-12-11
