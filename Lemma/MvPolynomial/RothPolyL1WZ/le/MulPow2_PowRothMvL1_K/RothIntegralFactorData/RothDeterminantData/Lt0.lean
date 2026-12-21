module
public import Initialize.Tactic.Attr.Basic
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Structure.NumberTheory.RothAuxiliary.Part2
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {n : ℕ}
  {P : MvPolynomial (Fin (n + 1)) ℤ}
  {r : Fin (n + 1) → ℕ}
  {d : RothDeterminantData P r}
-- given
  (h_rlast : r[Fin.last n] > 0)
  (e : RothIntegralFactorData d) :
-- imply
  rothPolyL1 e.WZ ≤
    2 ^ (d.k * r[Fin.last n] + d.k * d.k + d.k * (∑ h : Fin (n + 1), r[h])) * rothMvL1 P ^ d.k := by
-- proof
  have succ_le_two_pow {n : ℕ} (hn : 0 < n) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      if hn0 : n = 0 then
        subst n
        norm_num
      else
        calc
          _ ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih (Nat.pos_of_ne_zero hn0))
          _ = 2 ^ (n + 1) := by
            rw [pow_succ]
            ring
  have factorial_le_two_pow_sq {k : ℕ} (hk : 0 < k) :
    k.factorial ≤ 2 ^ (k * k) := by
    have hktwo : k ≤ 2 ^ k :=
      (Nat.le_add_right k 1).trans (succ_le_two_pow hk)
    calc
      _ ≤ k ^ k := Nat.factorial_le_pow k
      _ ≤ (2 ^ k) ^ k := by gcongr
      _ = 2 ^ (k * k) := by rw [pow_mul]
  have hkr : 0 < d.k * r[Fin.last n] := Nat.mul_pos d.k_pos h_rlast
  calc
    _ ≤ (d.k * r[Fin.last n] + 1) * (d.k.factorial * (2 ^ (∑ h : Fin (n + 1), r[h]) * rothMvL1 P) ^ d.k) := e.WZ_l1
    _ ≤ 2 ^ (d.k * r[Fin.last n]) * (2 ^ (d.k * d.k) * (2 ^ (∑ h : Fin (n + 1), r[h]) * rothMvL1 P) ^ d.k) := by
      gcongr
      ·
        exact succ_le_two_pow hkr
      ·
        exact factorial_le_two_pow_sq d.k_pos
    _ = 2 ^ (d.k * r[Fin.last n] + d.k * d.k + d.k * (∑ h : Fin (n + 1), r[h])) * rothMvL1 P ^ d.k := by
      rw [mul_pow, ← pow_mul]
      have hring :
        2 ^ (d.k * r[Fin.last n]) * (2 ^ (d.k * d.k) * (2 ^ ((∑ h : Fin (n + 1), r[h]) * d.k) * rothMvL1 P ^ d.k)) =
          (2 ^ (d.k * r[Fin.last n]) * 2 ^ (d.k * d.k) * 2 ^ ((∑ h : Fin (n + 1), r[h]) * d.k)) * rothMvL1 P ^ d.k := by
        ring
      rw [hring, ← pow_add, ← pow_add]
      congr 2
      ring


-- created on 2026-10-21
-- updated on 2026-12-21
