module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Farey
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped Rat
open Farey
set_option maxHeartbeats 999999


/--
[fareySeq_sorted](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
@[path]
private lemma main
-- given
  (n : ℕ) :
-- imply
  (fareySeq n).SortedLT :=
-- proof
  Finset.sortedLT_sort _

/--
[fareySeq_sorted](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.fareySeq_sorted
-- given
  {n : ℕ} :
-- imply
  (fareySeq n).SortedLT :=
-- proof
  main n



/--
[fareySeq_nodup](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.fareySeq_nodup
  {n : ℕ} :
-- imply
  List.Nodup (fareySeq n) :=
-- proof
  Finset.sort_nodup _ _
@[simp] public abbrev Farey.mem_fareySeq_iff (n : ℕ) (q : ℚ) :
  q ∈ fareySeq n ↔ q ∈ fareyFinset n := by
  simp [fareySeq, Finset.mem_sort]
/-- Membership characterization: `q ∈ F_n` iff `0 ≤ q ≤ 1` and `q.den ≤ n`. -/
@[simp] public abbrev Farey.mem_fareyFinset_iff (n : ℕ) (q : ℚ) :
  q ∈ fareyFinset n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  constructor
  ·
    intro h
    simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at h
    obtain ⟨d, ⟨hd1, hdn⟩, a, ⟨ha0, had⟩, rfl⟩ := h
    have h0 : (0 : ℚ) ≤ (Rat.divInt (a : ℤ) (d : ℤ) : ℚ) := by
      rw [Rat.divInt_eq_div]
      positivity
    refine ⟨h0, ?_, (Nat.le_of_dvd (by omega)
      (by exact_mod_cast Rat.den_dvd (a : ℤ) (d : ℤ))).trans hdn⟩
    rw [Rat.divInt_eq_div, div_le_one (by positivity)]
    exact_mod_cast had
  ·
    intro ⟨h0, h1, hden⟩
    simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have hnum_le : q.num.natAbs ≤ q.den := by
      have h_le_one : q.num ≤ (q.den : ℤ) := Rat.num_le_denom_iff.mpr h1
      omega
    refine ⟨q.den, ⟨q.pos, hden⟩,
      q.num.natAbs, ⟨Nat.zero_le _, hnum_le⟩, ?_⟩
    have h_cast : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
    rw [h_cast, Rat.num_divInt_den]



/--
[fareyFinset_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.fareyFinset_mono
  {m n : ℕ}
-- given
  (hmn : m ≤ n) :
-- imply
  fareyFinset m ⊆ fareyFinset n := by
-- proof
  intro q hq
  rw [mem_fareyFinset_iff] at hq ⊢
  exact ⟨hq.1, hq.2.1, hq.2.2.trans hmn⟩



/--
[mediant_def](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.mediant_def
  {x y : ℚ} :
-- imply
  mediant x y = (Rat.divInt (x.num + y.num) ((x.den + y.den : ℕ) : ℤ) : ℚ) :=
-- proof
  rfl



/--
[divInt_lt_divInt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.divInt_lt_divInt {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) :
  (Rat.divInt a b : ℚ) < Rat.divInt c d ↔ a * d < c * b := by
  constructor
  ·
    intro h
    have hle := (Rat.divInt_le_divInt hb hd).mp h.le
    have hnle : ¬ (Rat.divInt c d : ℚ) ≤ Rat.divInt a b := Rat.not_le.mpr h
    have hnle' : ¬ c * b ≤ a * d := by
      simpa only [Rat.divInt_le_divInt hd hb] using hnle
    omega
  ·
    intro h
    apply Rat.not_le.mp
    intro hle
    have hcross := (Rat.divInt_le_divInt hd hb).mp hle
    omega



/--
[mediant_between](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.mediant_between
  {x y : ℚ}
-- given
  (hxy : x < y) :
-- imply
  x < mediant x y ∧ mediant x y < y := by
-- proof
  have hx_den_pos : (0 : ℤ) < x.den := by exact_mod_cast x.pos
  have hy_den_pos : (0 : ℤ) < y.den := by exact_mod_cast y.pos
  have hsum_pos : (0 : ℤ) < x.den + y.den := by omega
  have hcross : x.num * y.den < y.num * x.den := (Rat.lt_iff x y).mp hxy
  constructor
  ·
    calc
      _ = (Rat.divInt x.num (x.den : ℤ) : ℚ) := (Rat.num_divInt_den x).symm
      _ < mediant x y := by
        apply (divInt_lt_divInt hx_den_pos hsum_pos).2
        nlinarith
  ·
    calc
      _ < (Rat.divInt y.num (y.den : ℤ) : ℚ) := by
        apply (divInt_lt_divInt hsum_pos hy_den_pos).2
        nlinarith
      _ = y := Rat.num_divInt_den y



/--
[mediant_mem_next_of_sum_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.mediant_mem_next_of_sum_eq
  (n : ℕ)
  (x y : ℚ)
-- given
  (hx : x ∈ fareyFinset n)
  (hy : y ∈ fareyFinset n)
  (hsum : x.den + y.den = n + 1) :
-- imply
  mediant x y ∈ fareyFinset (n + 1) := by
-- proof
  have h0 : 0 ≤ mediant x y := by
    have hx0 : 0 ≤ x := (mem_fareyFinset_iff n x |>.mp hx).1
    have hy0 : 0 ≤ y := (mem_fareyFinset_iff n y |>.mp hy).1
    have hx_num_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
    have hy_num_nn : 0 ≤ y.num := Rat.num_nonneg.mpr hy0
    rw [mediant, Rat.divInt_eq_div]
    exact div_nonneg (by exact_mod_cast add_nonneg hx_num_nn hy_num_nn) (by positivity)
  have h1 : mediant x y ≤ 1 := by
    have hx1 : x ≤ 1 := (mem_fareyFinset_iff n x |>.mp hx).2.1
    have hy1 : y ≤ 1 := (mem_fareyFinset_iff n y |>.mp hy).2.1
    have hx_le : (x.num : ℚ) ≤ (x.den : ℚ) := by
      have : (Rat.divInt x.num (x.den : ℤ) : ℚ) ≤ 1 := by
        simpa only [Rat.num_divInt_den] using hx1
      rwa [Rat.divInt_eq_div, div_le_one (by positivity)] at this
    have hy_le : (y.num : ℚ) ≤ (y.den : ℚ) := by
      have : (Rat.divInt y.num (y.den : ℤ) : ℚ) ≤ 1 := by
        simpa only [Rat.num_divInt_den] using hy1
      rwa [Rat.divInt_eq_div, div_le_one (by positivity)] at this
    unfold mediant
    rw [Rat.divInt_eq_div]
    rw [div_le_one (by positivity)]
    push_cast
    linarith
  apply (mem_fareyFinset_iff (n + 1) _).mpr
  refine ⟨h0, h1, ?_⟩
  have h_le_sum : (mediant x y).den ≤ x.den + y.den := by
    unfold mediant
    exact Nat.le_of_dvd (Nat.add_pos_left x.pos _)
      (by exact_mod_cast Rat.den_dvd (x.num + y.num) ((x.den + y.den : ℕ) : ℤ))
  omega



/--
[mediant_strict_between_of_neighbor](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.mediant_strict_between_of_neighbor
  {n : ℕ}
  {x y : ℚ}
-- given
  (h : IsFareyNeighbor n x y) :
-- imply
  x < mediant x y ∧ mediant x y < y :=
-- proof
  mediant_between h.2.2.1



/--
[neighbor_den_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.neighbor_den_le
  {n : ℕ}
  {x y : ℚ}
-- given
  (h : IsFareyNeighbor n x y) :
-- imply
  x.den ≤ n ∧ y.den ≤ n :=
-- proof
  ⟨(mem_fareyFinset_iff n x |>.mp h.1).2.2, (mem_fareyFinset_iff n y |>.mp h.2.1).2.2⟩



/--
[neighbor_den_sum_gt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.neighbor_den_sum_gt
  (n : ℕ)
  (x y : ℚ)
-- given
  (h : IsFareyNeighbor n x y) :
-- imply
  n < x.den + y.den := by
-- proof
  by_contra hle
  have hle' : x.den + y.den ≤ n := by omega
  have hx := h.1
  have hy := h.2.1
  refine h.2.2.2 (mediant x y) ?_ (mediant_between h.2.2.1)
  apply (mem_fareyFinset_iff n _).mpr
  refine ⟨(mem_fareyFinset_iff n x |>.mp hx).1.trans (mediant_between h.2.2.1).1.le,
    (mediant_between h.2.2.1).2.le.trans (mem_fareyFinset_iff n y |>.mp hy).2.1, ?_⟩
  have h_le_sum : (mediant x y).den ≤ x.den + y.den := by
    unfold mediant
    exact Nat.le_of_dvd (Nat.add_pos_left x.pos _)
      (by exact_mod_cast Rat.den_dvd (x.num + y.num) ((x.den + y.den : ℕ) : ℤ))
  omega



/--
[det_one_and_sum_gt_imp_neighbor](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.det_one_and_sum_gt_imp_neighbor
  (n : ℕ)
  (x y : ℚ)
-- given
  (hx : x ∈ fareyFinset n)
  (hy : y ∈ fareyFinset n)
  (hdet : y.num * (x.den : ℤ) = x.num * (y.den : ℤ) + 1)
  (hsum : n < x.den + y.den) :
-- imply
  IsFareyNeighbor n x y := by
-- proof
  have hxy : x < y := (Rat.lt_iff x y).2 (by omega)
  refine ⟨hx, hy, hxy, ?_⟩
  intro z hz ⟨hxz, hzy⟩
  have hxz' : x.num * (z.den : ℤ) < z.num * (x.den : ℤ) :=
    (x.lt_iff z).mp hxz
  have hzy' : z.num * (y.den : ℤ) < y.num * (z.den : ℤ) :=
    (Rat.lt_iff z y).mp hzy
  have hz_le : z.den ≤ n := (mem_fareyFinset_iff n z |>.mp hz).2.2
  have hleft : 1 ≤ z.num * (x.den : ℤ) - x.num * (z.den : ℤ) := by omega
  have hright : 1 ≤ y.num * (z.den : ℤ) - z.num * (y.den : ℤ) := by omega
  have hid : (z.den : ℤ) = (y.den : ℤ) * (z.num * x.den - x.num * z.den) + (x.den : ℤ) * (y.num * z.den - z.num * y.den) := calc
    _ = (z.den : ℤ) * 1 := by ring
    _ = (z.den : ℤ) * (y.num * x.den - x.num * y.den) := by rw [hdet]; ring
    _ = _ := by ring
  have h_ge_sum : (x.den + y.den : ℕ) ≤ z.den := by
    exact_mod_cast (show (x.den : ℤ) + y.den ≤ z.den by
      rw [hid]
      nlinarith [show (0 : ℤ) < x.den by exact_mod_cast x.pos,
        show (0 : ℤ) < y.den by exact_mod_cast y.pos])
  omega



/--
[IsFareyNeighbor.det_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.IsFareyNeighbor.det_eq_one
  {n : ℕ}
  {x y : ℚ}
-- given
  (h : IsFareyNeighbor n x y) :
-- imply
  y.num * (x.den : ℤ) = x.num * (y.den : ℤ) + 1 := by
-- proof
  have hx0 : 0 ≤ x := (mem_fareyFinset_iff n x).mp h.1 |>.1
  have hx1 : x ≤ 1 := (mem_fareyFinset_iff n x).mp h.1 |>.2.1
  have hxb : x.den ≤ n := (mem_fareyFinset_iff n x).mp h.1 |>.2.2
  have hyb : y.den ≤ n := (mem_fareyFinset_iff n y).mp h.2.1 |>.2.2
  let a := x.num.natAbs
  let b := x.den
  let c := y.num.natAbs
  let d := y.den
  have ha_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hc_nn : 0 ≤ y.num := Rat.num_nonneg.mpr ((mem_fareyFinset_iff n y).mp h.2.1 |>.1)
  have ha_eq : (a : ℤ) = x.num := by simp [a, Int.natAbs_of_nonneg ha_nn]
  have hc_eq : (c : ℤ) = y.num := by simp [c, Int.natAbs_of_nonneg hc_nn]
  have hx_eq : x = (Rat.divInt (a : ℤ) (b : ℤ) : ℚ) := calc
    _ = (Rat.divInt x.num (x.den : ℤ) : ℚ) := (Rat.num_divInt_den x).symm
    _ = (Rat.divInt (a : ℤ) (b : ℤ) : ℚ) := by rw [ha_eq]
  have hy_eq : y = (Rat.divInt (c : ℤ) (d : ℤ) : ℚ) := calc
    _ = (Rat.divInt y.num (y.den : ℤ) : ℚ) := (Rat.num_divInt_den y).symm
    _ = (Rat.divInt (c : ℤ) (d : ℤ) : ℚ) := by rw [hc_eq]
  have hab_lt : a < b := by
    have hxlt : x < 1 := h.2.2.1.trans_le ((mem_fareyFinset_iff n y).mp h.2.1).2.1
    have : x.num < (x.den : ℤ) := Rat.num_lt_denom_iff.mpr hxlt
    omega
  have hpos_b : 0 < b := x.pos
  have hpos_d : 0 < d := y.pos
  have hcop_ab : Nat.Coprime a b := by simpa [a, b] using x.reduced
  obtain ⟨p0, q0, hq0_pos, hq0_le, hp0_eq⟩ :
    ∃ p0 q0 : ℕ, 1 ≤ q0 ∧ q0 ≤ b ∧
      (b : ℤ) * (p0 : ℤ) = (a : ℤ) * (q0 : ℤ) + 1 := by
    obtain hb1 | hb1 := Classical.em (b = 1)
    ·
      refine ⟨1, 1, by omega, by omega, ?_⟩
      have ha0 : a = 0 := by omega
      simp [ha0, hb1]
    ·
      have hb_gt : 1 < b := by omega
      obtain ⟨u, hu_lt, hu_eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop_ab hb_gt
      let q0 := b - u
      have hu_pos : 0 < u := by
        by_contra hu
        have : u = 0 := by omega
        simp [this] at hu_eq
      have hq0_pos : 1 ≤ q0 := by simp [q0]; omega
      have hq0_le : q0 ≤ b := Nat.sub_le _ _
      have hdvd : b ∣ a * q0 + 1 := by
        have hmod : a * u ≡ 1 [MOD b] := by
          change a * u % b = 1 % b
          simpa [Nat.mod_eq_of_lt hb_gt] using hu_eq
        have hsum : a * q0 + a * u = a * b := by
          simp only [q0]
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hu_lt)]
        refine Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.rfl.add hmod.symm).trans ?_)
        rw [hsum]
        simpa [Nat.mul_comm] using (dvd_mul_right b a).modEq_zero_nat
      let p0 := (a * q0 + 1) / b
      refine ⟨p0, q0, hq0_pos, hq0_le, ?_⟩
      exact_mod_cast (Nat.mul_comm b p0).trans (Nat.div_mul_cancel hdvd)
  let k := (n - q0) / b
  let q := q0 + k * b
  let p := p0 + k * a
  have hq_le : q ≤ n := by
    simp only [q, k]
    have hmul := Nat.div_mul_le_self (n - q0) b
    omega
  have hn_lt : n < q + b := by
    have hq0n : q0 ≤ n := hq0_le.trans (show b ≤ n from hxb)
    have hlt : n - q0 < (n - q0) / b * b + b := Nat.lt_div_mul_add hpos_b
    simp only [q, k]
    omega
  have hp_eq : (b : ℤ) * (p : ℤ) = (a : ℤ) * (q : ℤ) + 1 := by
    simp only [p, q]
    push_cast
    nlinarith
  have hq_pos : 0 < q := by simp [q]; omega
  have hp_eq_nat : b * p = a * q + 1 := by exact_mod_cast hp_eq
  have hcop_pq : Nat.Coprime p q := by
    apply Nat.coprime_of_mul_modEq_one b
    change p * b % q = 1 % q
    rw [Nat.mul_comm, hp_eq_nat]
    simp
  have hp_le_q : p ≤ q := by
    have ha_int : (a : ℤ) ≤ (b : ℤ) - 1 := by omega
    have hp_int : (p : ℤ) ≤ q := by
      have hq_int : (1 : ℤ) ≤ q := by exact_mod_cast hq_pos
      nlinarith
    exact_mod_cast hp_int
  have hab_lt_pq : (Rat.divInt (a : ℤ) (b : ℤ) : ℚ) < (Rat.divInt (p : ℤ) (q : ℤ) : ℚ) := by
    apply (divInt_lt_divInt (by exact_mod_cast hpos_b) (by exact_mod_cast hq_pos)).2
    nlinarith
  have hpq_mem : (Rat.divInt (p : ℤ) (q : ℤ) : ℚ) ∈ fareyFinset n := by
    rw [mem_fareyFinset_iff]
    refine ⟨Rat.divInt_nonneg (by omega) (by omega), ?_, ?_⟩
    ·
      have hle : (Rat.divInt (p : ℤ) (q : ℤ) : ℚ) ≤ (Rat.divInt 1 1 : ℚ) :=
      (Rat.divInt_le_divInt (by exact_mod_cast hq_pos) (by norm_num)).2
        (by simpa using (show (p : ℤ) ≤ q by exact_mod_cast hp_le_q))
      simpa using hle
    · exact (Nat.le_of_dvd hq_pos
        (by exact_mod_cast Rat.den_dvd (p : ℤ) (q : ℤ))).trans hq_le
  have h_y_le_pq : (Rat.divInt (c : ℤ) (d : ℤ) : ℚ) ≤ (Rat.divInt (p : ℤ) (q : ℤ) : ℚ) := by
    by_contra hlt
    have hpq_lt_y : (Rat.divInt (p : ℤ) (q : ℤ) : ℚ) < (Rat.divInt (c : ℤ) (d : ℤ) : ℚ) :=
      Rat.not_le.mp hlt
    exact h.2.2.2 _ hpq_mem ⟨by rwa [hx_eq], by rwa [hy_eq]⟩
  have hDelta_pos : 1 ≤ (b : ℤ) * c - (a : ℤ) * d := by
    have hcross : (a : ℤ) * d < (c : ℤ) * b := by
      simpa [b, d, ha_eq, hc_eq] using (Rat.lt_iff x y).mp h.2.2.1
    nlinarith
  let E : ℤ := (p : ℤ) * d - (c : ℤ) * q
  let Delta : ℤ := (b : ℤ) * c - (a : ℤ) * d
  have hE_nonneg : 0 ≤ E := by
    have := (Rat.divInt_le_divInt (by exact_mod_cast hpos_d)
      (by exact_mod_cast hq_pos)).mp h_y_le_pq
    simp only [E]
    omega
  have hDelta_ge1 : 1 ≤ Delta := by simpa [Delta] using hDelta_pos
  have h_identity : (d : ℤ) = (b : ℤ) * E + (q : ℤ) * Delta := by
    simp only [E, Delta]
    nlinarith
  have hE_zero : E = 0 := by
    by_contra hne
    have hE_ge1 : 1 ≤ E := by omega
    have hd_ge : (b : ℤ) + q ≤ d := by
      rw [h_identity]
      nlinarith [show (0 : ℤ) < b by exact_mod_cast hpos_b,
        show (0 : ℤ) < q by exact_mod_cast hq_pos]
    have : n < d := by exact_mod_cast (show n < d by omega)
    exact (not_lt_of_ge hyb) this
  have hd_eq : (d : ℤ) = q * Delta := by
    rwa [hE_zero, mul_zero, zero_add] at h_identity
  have hcross_eq : (p : ℤ) * d = (c : ℤ) * q := by
    simp only [E] at hE_zero
    omega
  have hpq_eq : (Rat.divInt (p : ℤ) (q : ℤ) : ℚ) = (Rat.divInt (c : ℤ) (d : ℤ) : ℚ) := by
    apply (Rat.divInt_eq_divInt_iff (by exact_mod_cast hq_pos.ne')
      (by exact_mod_cast hpos_d.ne')).2
    omega
  have hcop_cd : Nat.Coprime c d := by simpa [c, d] using y.reduced
  have hq_eq_d : q = d := by
    have hdiv_eq : (p : ℚ) / (q : ℤ) = (c : ℚ) / (d : ℤ) := by
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hpq_eq
    have hpair := Rat.div_int_inj (by exact_mod_cast hq_pos) (by exact_mod_cast hpos_d)
      (by simpa using hcop_pq) (by simpa using hcop_cd) hdiv_eq
    exact_mod_cast hpair.2
  have hDelta_one : Delta = 1 := by
    have hmul : (d : ℤ) = (d : ℤ) * Delta := by simpa [hq_eq_d] using hd_eq
    have hzero : (d : ℤ) * (Delta - 1) = 0 := by nlinarith
    obtain hd | hdelta := mul_eq_zero.mp hzero
    · exact False.elim ((by exact_mod_cast hpos_d.ne' : (d : ℤ) ≠ 0) hd)
    · omega
  simp only [Delta] at hDelta_one
  calc
    _ = (c : ℤ) * b := by simp [b, hc_eq]
    _ = (a : ℤ) * d + 1 := by nlinarith
    _ = x.num * (y.den : ℤ) + 1 := by simp [d, ha_eq]



/--
[isFareyNeighbor_iff_det_and_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.isFareyNeighbor_iff_det_and_sum
  {n : ℕ}
  {x y : ℚ}
-- given
  (hx : x ∈ fareyFinset n)
  (hy : y ∈ fareyFinset n) :
-- imply
  IsFareyNeighbor n x y ↔
    y.num * (x.den : ℤ) = x.num * (y.den : ℤ) + 1 ∧ n < x.den + y.den := by
-- proof
  constructor
  ·
    intro h
    exact ⟨h.det_eq_one, neighbor_den_sum_gt n x y h⟩
  ·
    rintro ⟨hdet, hsum⟩
    exact det_one_and_sum_gt_imp_neighbor n x y hx hy hdet hsum



/--
[IsFareyNeighbor.mediant_not_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.IsFareyNeighbor.mediant_not_mem
  {n : ℕ}
  {x y : ℚ}
-- given
  (h : IsFareyNeighbor n x y) :
-- imply
  mediant x y ∉ fareyFinset n := by
-- proof
  intro hmem
  exact h.2.2.2 _ hmem (mediant_between h.2.2.1)



/--
[IsFareyNeighbor.mediant_mem_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.IsFareyNeighbor.mediant_mem_succ
  {n : ℕ}
  {x y : ℚ}
-- given
  (h : IsFareyNeighbor n x y)
  (hsum : x.den + y.den = n + 1) :
-- imply
  mediant x y ∈ fareyFinset (n + 1) ∧ mediant x y ∉ fareyFinset n :=
-- proof
  ⟨mediant_mem_next_of_sum_eq n x y h.1 h.2.1 hsum, h.mediant_not_mem⟩



/--
[farey_succ_generation](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev Farey.farey_succ_generation
  {n : ℕ}
  {q : ℚ}
-- given
  (hn : 0 < n) :
-- imply
  q ∈ fareyFinset (n + 1) ↔
    q ∈ fareyFinset n ∨
    ∃ x y : ℚ, IsFareyNeighbor n x y ∧ x.den + y.den = n + 1 ∧ q = mediant x y := by
-- proof
  constructor
  ·
    intro hq_succ
    obtain hq_n | hq_n := Classical.em (q ∈ fareyFinset n)
    · exact Or.inl hq_n
    ·
      right
      have hq0 : 0 ≤ q := (mem_fareyFinset_iff (n + 1) q).mp hq_succ |>.1
      have hq1 : q ≤ 1 := (mem_fareyFinset_iff (n + 1) q).mp hq_succ |>.2.1
      have hqden_le : q.den ≤ n + 1 := (mem_fareyFinset_iff (n + 1) q).mp hq_succ |>.2.2
      have hqden_gt : n < q.den := by
        by_contra hle
        have : q.den ≤ n := by omega
        exact hq_n ((mem_fareyFinset_iff n q).mpr ⟨hq0, hq1, this⟩)
      have hqden_eq : q.den = n + 1 := by omega
      have hq_ne_zero : q ≠ 0 := by
        intro hqz
        subst q
        apply hq_n
        rw [mem_fareyFinset_iff]
        simp
        omega
      have hq_ne_one : q ≠ 1 := by
        intro hqo
        subst q
        apply hq_n
        rw [mem_fareyFinset_iff]
        simp
        omega
      have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_ne_zero)
      have hq_lt_one : q < 1 := lt_of_le_of_ne hq1 hq_ne_one
      have h0_mem : (0 : ℚ) ∈ fareyFinset n := by
        rw [mem_fareyFinset_iff]
        simp
        omega
      have h1_mem : (1 : ℚ) ∈ fareyFinset n := by
        rw [mem_fareyFinset_iff]
        simp
        omega
      let lower := (fareyFinset n).filter (· < q)
      have hlower : lower.Nonempty := ⟨0, by simp [lower, h0_mem, hq_pos]⟩
      let x := lower.max' hlower
      have hx_lower : x ∈ lower := Finset.max'_mem _ _
      have hx_mem : x ∈ fareyFinset n := (Finset.mem_filter.mp hx_lower).1
      have hx_lt_q : x < q := (Finset.mem_filter.mp hx_lower).2
      have hx_max : ∀ r ∈ fareyFinset n, r < q → r ≤ x := by
        intro r hr hrq
        exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hr, hrq⟩)
      let upper := (fareyFinset n).filter (q < ·)
      have hupper : upper.Nonempty := ⟨1, by simp [upper, h1_mem, hq_lt_one]⟩
      let y := upper.min' hupper
      have hy_upper : y ∈ upper := Finset.min'_mem _ _
      have hy_mem : y ∈ fareyFinset n := (Finset.mem_filter.mp hy_upper).1
      have hq_lt_y : q < y := (Finset.mem_filter.mp hy_upper).2
      have hy_min : ∀ r ∈ fareyFinset n, q < r → y ≤ r := by
        intro r hr hqr
        exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hqr⟩)
      have hxy_neighbor : IsFareyNeighbor n x y := by
        refine ⟨hx_mem, hy_mem, hx_lt_q.trans hq_lt_y, ?_⟩
        intro z hz ⟨hxz, hzy⟩
        obtain hzq | rfl | hqz := lt_trichotomy z q
        · exact (not_lt_of_ge (hx_max z hz hzq)) hxz
        · exact hq_n hz
        · exact (not_lt_of_ge (hy_min z hz hqz)) hzy
      have hdet_xy := hxy_neighbor.det_eq_one
      have hsum_gt := neighbor_den_sum_gt n x y hxy_neighbor
      have hA : 1 ≤ q.num * (x.den : ℤ) - x.num * (q.den : ℤ) := by
        have := (Rat.lt_iff x q).mp hx_lt_q
        omega
      have hB : 1 ≤ y.num * (q.den : ℤ) - q.num * (y.den : ℤ) := by
        have := (q.lt_iff y).mp hq_lt_y
        omega
      have hid : (q.den : ℤ) * (y.num * (x.den : ℤ) - x.num * (y.den : ℤ)) =
        (y.den : ℤ) * (q.num * (x.den : ℤ) - x.num * (q.den : ℤ)) + (x.den : ℤ) * (y.num * (q.den : ℤ) - q.num * (y.den : ℤ)) := by
        ring
      have hdet : y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1 := by omega
      have hxden_pos : (0 : ℤ) < x.den := by exact_mod_cast x.pos
      have hyden_pos : (0 : ℤ) < y.den := by exact_mod_cast y.pos
      have hle : (x.den : ℤ) + y.den ≤ q.den := by
        rw [hdet, mul_one] at hid
        nlinarith
      have hge : (q.den : ℤ) ≤ x.den + y.den := by
        exact_mod_cast (show q.den ≤ x.den + y.den by omega)
      have hsum_eq : x.den + y.den = n + 1 := by omega
      have hAeq : q.num * (x.den : ℤ) - x.num * (q.den : ℤ) = 1 := by
        rw [hdet, mul_one] at hid
        nlinarith
      have hq_num_eq : q.num = x.num + y.num := by
        have hqden : (q.den : ℤ) = (x.den : ℤ) + (y.den : ℤ) := by
          exact_mod_cast hqden_eq.trans hsum_eq.symm
        rw [hqden] at hAeq
        have hmul : (q.num - x.num - y.num) * (x.den : ℤ) = 0 := by
          nlinarith [hAeq, hdet]
        obtain hnum | hden := mul_eq_zero.mp hmul
        · omega
        ·
          have : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
          exact False.elim (this hden)
      refine ⟨x, y, hxy_neighbor, hsum_eq, ?_⟩
      calc
        _ = (Rat.divInt q.num (q.den : ℤ) : ℚ) := (Rat.num_divInt_den q).symm
        _ = (Rat.divInt (x.num + y.num) ((x.den + y.den : ℕ) : ℤ) : ℚ) := by
          rw [hq_num_eq, hqden_eq, hsum_eq]
        _ = mediant x y := rfl
  ·
    rintro (hq | ⟨x, y, hxy, hsum, rfl⟩)
    · exact fareyFinset_mono (Nat.le_succ n) hq
    · exact mediant_mem_next_of_sum_eq n x y hxy.1 hxy.2.1 hsum


/--
[mem_fareyFinset_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev mem_fareyFinset_iff_eq
  {n : ℕ}
  {q : ℚ} :
-- imply
  q ∈ fareyFinset n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
-- proof
  apply Farey.mem_fareyFinset_iff n q

/--
[mem_fareySeq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Farey.lean)
-/
public abbrev mem_fareySeq_iff_eq
  {n : ℕ}
  {q : ℚ} :
-- imply
  q ∈ fareySeq n ↔ q ∈ fareyFinset n := by
-- proof
  apply Farey.mem_fareySeq_iff n q


-- created on 2026-10-20
-- updated on 2026-12-22
