import Def.Data.List.Slice
import Lemma.Int.EqSign_1.of.Gt_0
import Lemma.Int.Mod.eq.Zero.of.ModAdd.eq.Mod.Ne_0
import Lemma.Int.Sign.eq.Neg1.of.Lt_0
open Int Slice


private lemma mem_sliced_indices_pos
  {start stop step : ℕ}
-- given
  (h_start : start < stop)
  (h_stop : stop ≤ n)
  (h_step : step > 0)
  (x : Fin n)
  (hmem : x ∈ Nat.sliced_indices h_start h_stop h_step) :
-- imply
  ∃ k, x.val = start + k * step := by
-- proof
  unfold Nat.sliced_indices at hmem
  rw [List.mem_cons] at hmem
  obtain h_head | h_tail := hmem
  ·
    refine ⟨0, ?_⟩
    simpa using congrArg Fin.val h_head
  ·
    split_ifs at h_tail with h_if
    ·
      obtain ⟨k, hk⟩ := mem_sliced_indices_pos h_if h_stop h_step x h_tail
      refine ⟨k + 1, ?_⟩
      rw [hk]
      simp [Nat.add_mul, Nat.add_comm, Nat.add_assoc]
    ·
      simp at h_tail


private lemma mem_sliced_indices_pos_lt_stop
  {start stop step : ℕ}
-- given
  (h_start : start < stop)
  (h_stop : stop ≤ n)
  (h_step : step > 0)
  (x : Fin n)
  (hmem : x ∈ Nat.sliced_indices h_start h_stop h_step) :
-- imply
  x.val < stop := by
-- proof
  unfold Nat.sliced_indices at hmem
  rw [List.mem_cons] at hmem
  obtain h_head | h_tail := hmem
  ·
    simpa using congrArg Fin.val h_head ▸ h_start
  ·
    split_ifs at h_tail with h_if
    ·
      exact mem_sliced_indices_pos_lt_stop h_if h_stop h_step x h_tail
    ·
      simp at h_tail


private lemma mem_sliced_indices_pos_go
  {start stop step : ℕ}
-- given
  (h_start : start < stop)
  (h_stop : stop ≤ n)
  (h_step : step > 0)
  (x : Fin n)
  (k : ℕ)
  (hk : x.val = start + k * step)
  (h_lt : x.val < stop) :
-- imply
  x ∈ Nat.sliced_indices h_start h_stop h_step := by
-- proof
  induction k with
  | zero =>
    unfold Nat.sliced_indices
    rw [List.mem_cons]
    apply Or.inl (Fin.ext ?_)
    simpa [zero_mul, add_zero] using hk
  | succ k ih =>
    unfold Nat.sliced_indices
    rw [List.mem_cons]
    refine Or.inr ?_
    if h_if : start + step < stop then
      rw [dite_eq_left h_if]
      apply mem_sliced_indices_pos_go _ h_stop h_step x k _ h_lt
      rw [hk]
      ring
    else
      exfalso
      rw [hk] at h_lt
      apply not_le.mpr h_lt
      calc
        stop ≤ start + step := le_of_not_gt h_if
        _ ≤ start + (k + 1) * step := by
          gcongr
          have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left step h1


private lemma mem_sliced_indices_neg_go
  {start stop step : ℕ}
-- given
  (h_stop : stop < start)
  (h_start : start ≤ n)
  (h_step : step > 0)
  (x : Fin n)
  (k : ℕ)
  (hk : x.val + k * step + 1 = start)
  (h_ge : stop ≤ x.val) :
-- imply
  x ∈ Nat.sliced_indices' h_stop h_start h_step := by
-- proof
  induction k with
  | zero =>
    unfold Nat.sliced_indices'
    rw [List.mem_cons]
    apply Or.inl (Fin.ext ?_)
    grind
  | succ k ih =>
    unfold Nat.sliced_indices'
    rw [List.mem_cons]
    refine Or.inr ?_
    if h_if : start - step > stop then
      rw [dite_eq_left h_if]
      apply mem_sliced_indices_neg_go h_if (by omega) h_step x k _ h_ge
      grind
    else
      grind


private lemma mem_sliced_indices_neg
  {start stop step : ℕ}
-- given
  (h_stop : stop < start)
  (h_start : start ≤ n)
  (h_step : step > 0)
  (x : Fin n)
  (hmem : x ∈ Nat.sliced_indices' h_stop h_start h_step) :
-- imply
  ∃ k, x.val + k * step + 1 = start := by
-- proof
  unfold Nat.sliced_indices' at hmem
  rw [List.mem_cons] at hmem
  obtain h_head | h_tail := hmem
  ·
    refine ⟨0, ?_⟩
    have hx_eq : x.val = start - 1 := congrArg Fin.val h_head
    omega
  ·
    split_ifs at h_tail with h_if
    ·
      obtain ⟨k, hk⟩ := mem_sliced_indices_neg h_if (by omega) h_step x h_tail
      refine ⟨k + 1, ?_⟩
      calc
        x.val + (k + 1) * step + 1 = x.val + k * step + 1 + step := by ring
        _ = (start - step) + step := by rw [hk]
        _ = start := Nat.sub_add_cancel (by omega)
    ·
      simp at h_tail


private lemma mem_sliced_indices_neg_ge_stop
  {start stop step : ℕ}
-- given
  (h_stop : stop < start)
  (h_start : start ≤ n)
  (h_step : step > 0)
  (x : Fin n)
  (hmem : x ∈ Nat.sliced_indices' h_stop h_start h_step) :
-- imply
  stop ≤ x.val := by
-- proof
  unfold Nat.sliced_indices' at hmem
  rw [List.mem_cons] at hmem
  obtain h_head | h_tail := hmem
  ·
    have hx_eq : x.val = start - 1 := congrArg Fin.val h_head
    omega
  ·
    split_ifs at h_tail with h_if
    ·
      exact mem_sliced_indices_neg_ge_stop h_if (by omega) h_step x h_tail
    ·
      simp at h_tail


private lemma exists_eq_mul_of_mod_eq_zero
  {j step : ℕ}
-- given
  (_h_step : 0 < step)
  (h : j % step = 0) :
-- imply
  ∃ k, j = k * step :=
-- proof
  ⟨j / step, Eq.symm (Nat.mul_comm step (j / step) ▸ Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h))⟩


private lemma mem_sliced_indices_one
  {start stop : ℕ}
-- given
  (h_start : start < stop)
  (h_stop : stop ≤ n)
  (x : Fin n)
  (h_start_le : start ≤ x.val)
  (h_x_lt_stop : x.val < stop) :
-- imply
  x ∈ Nat.sliced_indices h_start h_stop Nat.one_pos := by
-- proof
  unfold Nat.sliced_indices
  rw [List.mem_cons]
  if hx_eq : x.val = start then
    exact Or.inl (Fin.ext hx_eq)
  else
    refine Or.inr ?_
    split_ifs with h_if
    ·
      exact mem_sliced_indices_one h_if h_stop x (by omega) h_x_lt_stop
    ·
      exfalso
      omega


private lemma mem_sliced_indices_neg_one
  {start stop : ℕ}
-- given
  (h_stop : stop < start)
  (h_start : start ≤ n)
  (x : Fin n)
  (h_stop_le : stop ≤ x.val)
  (h_x_lt_start : x.val < start) :
-- imply
  x ∈ Nat.sliced_indices' h_stop h_start Nat.one_pos := by
-- proof
  unfold Nat.sliced_indices'
  rw [List.mem_cons]
  if hx_eq : x.val + 1 = start then
    refine Or.inl (Fin.ext ?_)
    grind
  else
    refine Or.inr ?_
    split_ifs with h_if
    ·
      exact mem_sliced_indices_neg_one h_if (by omega) x (by omega) (by omega)
    ·
      exfalso
      omega


/--
attribute generated:
- [path](?lemma=Set.In_Range.is.Mod.In_Range)
- [comm](?lemma=Set.In_Range.is.Mod.In_Range)
- [mp](?lemma=Set.In_Range.is.Mod.In_Range)
- [mpr](?lemma=Set.In_Range.is.Mod.In_Range)
-/
@[path, comm, mp, mpr]
private lemma main
  {n : ℕ}
  {a b d : ℤ}
-- given
  (x : Fin n) :
-- imply
  x ∈ Slice.range ⟨a, b, d⟩ n ↔ x ∈ Slice.range ⟨a, b, sign d⟩ n ∧ (x : ℤ) % d = (Slice.begin ⟨a, b, d⟩ n : ℤ) % d := by
-- proof
  constructor
  · intro h
    if hd₀ : d = 0 then
      subst hd₀
      simp [Slice.range] at h
    else if hd : 0 < d then
      have hsign := EqSign_1.of.Gt_0 hd
      match d, hd with
      | Int.ofNat (step + 1), _ =>
        simp only [Slice.range, Int.ofNat_eq_natCast] at h ⊢
        split_ifs at h
        · simp at h
        ·
          let start := (Add_Mul_DivSub1Sign_2 n a).toNat
          let stop := (Add_Mul_DivSub1Sign_2 n b).toNat.min n
          have h_stop_le : stop ≤ n := by grind
          obtain ⟨k, hk⟩ := mem_sliced_indices_pos (by grind) h_stop_le (Nat.succ_pos step) x h
          constructor
          ·
            have h_start_lt : start < stop := by grind
            rw [hsign]
            split
            ·
              split
              ·
                grind
              ·
                rw [dite_eq_right (not_le.mpr h_start_lt)]
                convert mem_sliced_indices_one h_start_lt h_stop_le x ?_ (mem_sliced_indices_pos_lt_stop h_start_lt h_stop_le (Nat.succ_pos step) x h) using 1
                ·
                  grind
                ·
                  rw [hk]
                  omega
            ·
              grind
          ·
            have h_norm : Slice.begin ⟨a, b, ↑(step + 1)⟩ n = start := by
              unfold Slice.begin
              simp [start]
            have h_x : (x : ℤ) = (start + k * step.succ : ℤ) := by
              push_cast
              exact_mod_cast hk
            rw [h_x, h_norm]
            simp [Int.add_emod]
      | Int.negSucc _, hd =>
        simp only [Slice.range] at h ⊢
        simp at hd
    else
      have hd' : d < 0 := lt_of_le_of_ne (not_lt.mp hd) (by rintro rfl; exact hd₀ rfl)
      have hsign := Sign.eq.Neg1.of.Lt_0 hd'
      match d, hd' with
      | Int.negSucc step, _ =>
        simp only [Slice.range, Int.negSucc_eq] at h ⊢
        split_ifs at h
        ·
          simp at h
        ·
          let start := (Add_Mul_DivSub1Sign_2 n a + 1).toNat.min n
          have h_stop_lt : (Add_Mul_DivSub1Sign_2 n b + 1).toNat < start := by grind
          have h_start_le : start ≤ n := by grind
          obtain ⟨k, hk⟩ := mem_sliced_indices_neg h_stop_lt h_start_le (Nat.succ_pos step) x h
          have h_stop_le := mem_sliced_indices_neg_ge_stop h_stop_lt h_start_le (Nat.succ_pos step) x h
          have h_x_lt_start : x.val < start := by omega
          have hk' : x.val = start - 1 - k * step.succ := by omega
          constructor
          ·
            rw [hsign]
            split
            ·
              grind
            ·
              rw [dite_eq_right (not_le.mpr h_stop_lt)]
              convert mem_sliced_indices_neg_one h_stop_lt h_start_le x h_stop_le h_x_lt_start using 1
              grind
          ·
            let m := start - 1
            have h_norm : Slice.begin ⟨a, b, (-[step+1])⟩ n = m := by
              dsimp [m, start]
              unfold Slice.begin
              simp
            have h_norm' : Slice.begin ⟨a, b, (-(↑step + 1))⟩ n = m := by
              rw [← Int.negSucc_eq, h_norm]
            have h_le : k * step.succ ≤ m := by omega
            have h_x_val : (x.val : ℤ) = (m : ℤ) + (k : ℤ) * (-[step+1]) := by
              rw [hk']
              rw [Nat.cast_sub h_le]
              simp [Int.negSucc_eq]
              ring
            have h_x : (x : ℤ) = (m : ℤ) + (k : ℤ) * (-[step+1]) := by simpa using h_x_val
            rw [h_x, h_norm']
            have h_d : (-[step+1] : ℤ) = -(↑step + 1) := by simp [Int.negSucc_eq]
            rw [h_d]
            simp [Int.add_emod]
      | Int.ofNat a, hd =>
        simp only [Slice.range] at h ⊢
        apply absurd hd (not_lt.mpr ?_)
        grind
  ·
    intro h
    obtain ⟨h_sign, h_mod⟩ := h
    if hd₀ : d = 0 then
      subst hd₀
      simp [Slice.range] at h_sign ⊢
    else if hd : 0 < d then
      have hsign := EqSign_1.of.Gt_0 hd
      match d, hd with
      | Int.ofNat (step + 1), _ =>
        rw [hsign] at h_sign
        simp only [Slice.range] at h_sign ⊢
        split_ifs at h_sign
        ·
          simp at h_sign
        ·
          let start := (Add_Mul_DivSub1Sign_2 n a).toNat
          let stop := (Add_Mul_DivSub1Sign_2 n b).toNat.min n
          have h_start_lt : start < stop := by grind
          have h_stop_le : stop ≤ n := by simp [stop]
          have h_norm : Slice.begin ⟨a, b, ↑(step + 1)⟩ n = start := by
            unfold Slice.begin
            simp [start]
          have h_mod_nat : x.val % step.succ = start % step.succ := by
            have h1 : (x.val : ℤ) % ↑(step + 1) = (start : ℤ) % ↑(step + 1) := by
              rw [← h_norm, Fin.val]
              exact h_mod
            exact_mod_cast h1
          obtain ⟨j, hj⟩ := mem_sliced_indices_pos h_start_lt h_stop_le Nat.one_pos x h_sign
          have h_x_lt_stop := mem_sliced_indices_pos_lt_stop h_start_lt h_stop_le Nat.one_pos x h_sign
          have hj_mod : j % step.succ = 0 := by
            have hj := Mod.eq.Zero.of.ModAdd.eq.Mod.Ne_0
              (show (step.succ : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero step))
              (show ((start : ℤ) + j) % (step.succ : ℤ) = (start : ℤ) % (step.succ : ℤ) by
                exact_mod_cast (by simpa [hj, Nat.one_mul] using h_mod_nat))
            exact_mod_cast hj
          obtain ⟨k, hk⟩ := exists_eq_mul_of_mod_eq_zero (Nat.succ_pos step) hj_mod
          have h_mem := mem_sliced_indices_pos_go h_start_lt h_stop_le (Nat.succ_pos step) x k (by rw [hj, hk, Nat.mul_comm, Nat.one_mul]) h_x_lt_stop
          rw [dite_eq_right (not_le.mpr h_start_lt)]
          exact h_mem
      | Int.negSucc _, hd =>
        simp at hd
    else
      have hd' : d < 0 := lt_of_le_of_ne (not_lt.mp hd) (by rintro rfl; exact hd₀ rfl)
      have hsign := Sign.eq.Neg1.of.Lt_0 hd'
      match d, hd' with
      | Int.negSucc step, _ =>
        have h_sign' : x ∈ Slice.range ⟨a, b, (-1 : ℤ)⟩ n := by simpa [hsign] using h_sign
        unfold Slice.range at h_sign'
        dsimp [Slice.step, Slice.mk] at h_sign'
        split at h_sign'
        ·
          rename_i step0 heq
          have : (0 : ℤ) ≤ Int.ofNat step0 := Int.natCast_nonneg step0
          linarith [heq]
        ·
          rename_i step0 heq
          have hstep0 : step0 = 0 := Int.negSucc.inj heq.symm
          split_ifs at h_sign'
          ·
            simp at h_sign'
          ·
            let start := (Add_Mul_DivSub1Sign_2 n a + 1).toNat.min n
            have h_stop_lt : (Add_Mul_DivSub1Sign_2 n b + 1).toNat < start := by
              dsimp [start]
              exact Nat.lt_of_not_le (by assumption)
            have h_start_le : start ≤ n := by simp [start]
            let m := start - 1
            have h_norm : Slice.begin ⟨a, b, (-[step+1])⟩ n = m := by
              dsimp [m, start]
              unfold Slice.begin
              simp
            have h_sign'' : x ∈ Nat.sliced_indices' h_stop_lt h_start_le Nat.one_pos := by simpa [hstep0] using h_sign'
            have h_stop_le := mem_sliced_indices_neg_ge_stop h_stop_lt h_start_le Nat.one_pos x h_sign''
            obtain ⟨j, hj⟩ := mem_sliced_indices_neg h_stop_lt h_start_le Nat.one_pos x h_sign''
            have hx_eq : x.val = m - j := by omega
            have hj_mod : j % step.succ = 0 := by
              have hj_le : j ≤ m := by omega
              have h1 : ((m : ℤ) - j) % (-[step+1]) = ((m : ℤ) % (-[step+1])) := by
                simpa [Int.natCast_sub hj_le, hx_eq, Fin.val, h_norm] using h_mod
              have h2 : ((m : ℤ) - (m - j : ℤ)) % (-[step+1]) = 0 := by
                rw [Int.sub_emod, h1, sub_self, Int.zero_emod]
              have h3 : (j : ℤ) % (-[step+1]) = 0 := by
                simpa [Int.natCast_sub, hx_eq] using h2
              have h_d : (-[step+1] : ℤ) = -(↑step + 1) := by simp [Int.negSucc_eq]
              rw [h_d, Int.emod_neg] at h3
              exact_mod_cast h3
            obtain ⟨k, hk⟩ := exists_eq_mul_of_mod_eq_zero (Nat.succ_pos step) hj_mod
            have h_mem := mem_sliced_indices_neg_go h_stop_lt h_start_le (Nat.succ_pos step) x k (by rw [← hk, ← hj]; omega) h_stop_le
            simp only [Slice.range]
            rw [dite_eq_right (not_le.mpr h_stop_lt)]
            exact h_mem
      | Int.ofNat a, hd =>
        simp only [Slice.range] at h_sign ⊢
        apply absurd hd (not_lt.mpr ?_)
        grind


-- created on 2023-05-30
-- updated on 2026-10-26
