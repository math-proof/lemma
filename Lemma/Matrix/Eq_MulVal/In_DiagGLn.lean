module
public import Def.v1.Atlas.Buildings.code.Building.IwahoriGLnDefs
open Matrix DVRContext


/--
[diag_mul_entry](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
@[path]
private lemma main
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {d : GL (Fin n) C.k}
  {A : C.k ^ (n × n)}
  {i j : Fin n}
-- given
  (h₀ : d ∈ DiagGLn C n) :
-- imply
  (d.val * A) i j = d.val i i * A i j := by
-- proof
  simp only [mul_apply]
  rw [Finset.sum_eq_single i]
  ·
    intro b _ hbi; simp [h₀ i b (Ne.symm hbi)]
  ·
    intro h; exact absurd (Finset.mem_univ i) h

/--
[mul_diag_entry](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma mul_diag_entry
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {A : C.k ^ (n × n)}
  {d : GL (Fin n) C.k}
  {i j : Fin n}
-- given
  (h₀ : d ∈ DiagGLn C n) :
-- imply
  (A * d.val) i j = A i j * d.val j j := by
-- proof
  simp only [mul_apply]
  rw [Finset.sum_eq_single j]
  ·
    intro b _ hbj; simp [h₀ b j hbj]
  ·
    intro h; exact absurd (Finset.mem_univ j) h

/--
[diag_entry_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma diag_entry_ne_zero
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {d : GL (Fin n) C.k}
  {i : Fin n}
-- given
  (h₀ : d ∈ DiagGLn C n) :
-- imply
  d.val i i ≠ 0 := by
-- proof
  have h1 : d.val * d⁻¹.val = 1 := by exact_mod_cast d.mul_inv
  have h3 : (d.val * d⁻¹.val) i i = 1 := by rw [h1]; simp
  rw [main (d := d) h₀] at h3
  intro heq; rw [heq, zero_mul] at h3; exact zero_ne_one h3

/--
[diag_inv_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma diag_inv_mem
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {d : GL (Fin n) C.k}
-- given
  (h₀ : d ∈ DiagGLn C n) :
-- imply
  d⁻¹ ∈ DiagGLn C n := by
-- proof
  intro i j hij
  have h1 : d.val * d⁻¹.val = 1 := by exact_mod_cast d.mul_inv
  have h2 : (d.val * d⁻¹.val) i j = 0 := by rw [h1]; simp [hij]
  rw [main (d := d) h₀] at h2
  exact (mul_eq_zero.mp h2).resolve_left (diag_entry_ne_zero h₀)

/--
[diag_inv_entry](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma diag_inv_entry
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {d : GL (Fin n) C.k}
  {i : Fin n}
-- given
  (h₀ : d ∈ DiagGLn C n) :
-- imply
  d⁻¹.val i i = (d.val i i)⁻¹ := by
-- proof
  have h1 : d.val * d⁻¹.val = 1 := by exact_mod_cast d.mul_inv
  have h3 : (d.val * d⁻¹.val) i i = 1 := by rw [h1]; simp
  rw [main (d := d) h₀] at h3
  exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h3)

/--
[lower_unip_inv_above_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma lower_unip_inv_above_aux
  {C : DVRContext} [DVRClosureGL2 C]
  {n d : ℕ}
  {L : GL (Fin n) C.k}
-- given
  (h₀ : L ∈ LowerUnipGLn C n)
  (h₁ : L⁻¹.val * L.val = 1) :
-- imply
  ∀ j : Fin n, n - j.val ≤ d + 1 → ∀ i : Fin n, i.val < j.val → L⁻¹.val i j = 0 := by
-- proof
  induction d with
  | zero =>
    intro j hj i hij
    have h_entry : (L⁻¹.val * L.val) i j = 0 := by
      rw [h₁]; simp [show i ≠ j from Fin.ne_of_val_ne (Nat.ne_of_lt hij)]
    rw [mul_apply, Finset.sum_eq_single j] at h_entry
    ·
      simpa [h₀.1 j] using h_entry
    ·
      intro b _ hbj
      if h : b.val < j.val then
        simp [h₀.2 b j h]
      else
        exfalso; have := b.isLt; omega
    ·
      intro h; exact absurd (Finset.mem_univ j) h
  | succ d ih =>
    intro j hj i hij
    have h_entry : (L⁻¹.val * L.val) i j = 0 := by
      rw [h₁]; simp [show i ≠ j from Fin.ne_of_val_ne (Nat.ne_of_lt hij)]
    rw [mul_apply, Finset.sum_eq_single j] at h_entry
    ·
      simpa [h₀.1 j] using h_entry
    ·
      intro b _ hbj
      if h : b.val < j.val then
        simp [h₀.2 b j h]
      else
        simp [ih b (by omega) i (by omega)]
    ·
      intro h; exact absurd (Finset.mem_univ j) h

/--
[lower_unip_inv_above](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma lower_unip_inv_above
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {L : GL (Fin n) C.k}
  {i j : Fin n}
-- given
  (h₀ : L ∈ LowerUnipGLn C n)
  (h₁ : i.val < j.val) :
-- imply
  L⁻¹.val i j = 0 :=
-- proof
  lower_unip_inv_above_aux (d := n) h₀ (by exact_mod_cast L.inv_mul) j (by omega) i h₁

/--
[lower_unip_inv_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma lower_unip_inv_diag
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {L : GL (Fin n) C.k}
  {i : Fin n}
-- given
  (h₀ : L ∈ LowerUnipGLn C n) :
-- imply
  L⁻¹.val i i = 1 := by
-- proof
  have hIL : L⁻¹.val * L.val = 1 := by exact_mod_cast L.inv_mul
  have h_entry : (L⁻¹.val * L.val) i i = 1 := by rw [hIL]; simp
  rw [mul_apply, Finset.sum_eq_single i] at h_entry
  ·
    simpa [h₀.1 i] using h_entry
  ·
    intro b _ hbi
    if h : b.val < i.val then
      simp [h₀.2 b i h]
    else
      simp [lower_unip_inv_above (i := i) (j := b) h₀ (by omega)]
  ·
    intro h; exact absurd (Finset.mem_univ i) h

/--
[lower_unip_mul_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma lower_unip_mul_diag
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {L₁ L₂ : GL (Fin n) C.k}
  {i : Fin n}
-- given
  (h₀ : L₁ ∈ LowerUnipGLn C n)
  (h₁ : L₂ ∈ LowerUnipGLn C n) :
-- imply
  (L₁.val * L₂.val) i i = 1 := by
-- proof
  simp only [mul_apply]
  rw [Finset.sum_eq_single i]
  ·
    simp [h₀.1 i, h₁.1 i]
  ·
    intro b _ hbi
    if h : i.val < b.val then
      simp [h₀.2 i b h]
    else
      simp [h₁.2 b i (by omega)]
  ·
    intro h; exact absurd (Finset.mem_univ i) h

/--
[lower_unip_mul_above](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma lower_unip_mul_above
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {L₁ L₂ : GL (Fin n) C.k}
  {i j : Fin n}
-- given
  (h₀ : L₁ ∈ LowerUnipGLn C n)
  (h₁ : L₂ ∈ LowerUnipGLn C n)
  (h₂ : i.val < j.val) :
-- imply
  (L₁.val * L₂.val) i j = 0 := by
-- proof
  simp only [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  if h : i.val < k.val then
    simp [h₀.2 i k h]
  else
    have hkj : k.val < j.val := lt_of_le_of_lt (not_lt.mp h) h₂
    simp [h₁.2 k j hkj]

/--
[upper_unip_inv_below_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma upper_unip_inv_below_aux
  {C : DVRContext} [DVRClosureGL2 C]
  {n d : ℕ}
  {U : GL (Fin n) C.k}
-- given
  (h₀ : U ∈ UpperUnipGLn C n)
  (h₁ : U⁻¹.val * U.val = 1) :
-- imply
  ∀ j : Fin n, j.val ≤ d → ∀ i : Fin n, i.val > j.val → U⁻¹.val i j = 0 := by
-- proof
  induction d with
  | zero =>
    intro j hj i hij
    have h_entry : (U⁻¹.val * U.val) i j = 0 := by
      rw [h₁]; simp [show i ≠ j from Fin.ne_of_val_ne (by omega)]
    rw [mul_apply, Finset.sum_eq_single j] at h_entry
    ·
      simpa [h₀.1 j] using h_entry
    ·
      intro b _ hbj
      if h : b.val > j.val then
        simp [h₀.2 b j h]
      else
        exfalso; omega
    ·
      intro h; exact absurd (Finset.mem_univ j) h
  | succ d ih =>
    intro j hj i hij
    have h_entry : (U⁻¹.val * U.val) i j = 0 := by
      rw [h₁]; simp [show i ≠ j from Fin.ne_of_val_ne (by omega)]
    rw [mul_apply, Finset.sum_eq_single j] at h_entry
    ·
      simpa [h₀.1 j] using h_entry
    ·
      intro b _ hbj
      if h : b.val > j.val then
        simp [h₀.2 b j h]
      else
        simp [ih b (by omega) i (by omega)]
    ·
      intro h; exact absurd (Finset.mem_univ j) h

/--
[upper_unip_inv_below](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma upper_unip_inv_below
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {U : GL (Fin n) C.k}
  {i j : Fin n}
-- given
  (h₀ : U ∈ UpperUnipGLn C n)
  (h₁ : i.val > j.val) :
-- imply
  U⁻¹.val i j = 0 :=
-- proof
  upper_unip_inv_below_aux (d := n) h₀ (by exact_mod_cast U.inv_mul) j (by omega) i h₁

/--
[upper_unip_inv_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma upper_unip_inv_diag
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {U : GL (Fin n) C.k}
  {i : Fin n}
-- given
  (h₀ : U ∈ UpperUnipGLn C n) :
-- imply
  U⁻¹.val i i = 1 := by
-- proof
  have hIU : U⁻¹.val * U.val = 1 := by exact_mod_cast U.inv_mul
  have h_entry : (U⁻¹.val * U.val) i i = 1 := by rw [hIU]; simp
  rw [mul_apply, Finset.sum_eq_single i] at h_entry
  ·
    simpa [h₀.1 i] using h_entry
  ·
    intro b _ hbi
    if h : b.val > i.val then
      simp [h₀.2 b i h]
    else
      simp [upper_unip_inv_below (i := i) (j := b) h₀ (by omega)]
  ·
    intro h; exact absurd (Finset.mem_univ i) h

/--
[upper_unip_mul_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma upper_unip_mul_diag
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {U₁ U₂ : GL (Fin n) C.k}
  {i : Fin n}
-- given
  (h₀ : U₁ ∈ UpperUnipGLn C n)
  (h₁ : U₂ ∈ UpperUnipGLn C n) :
-- imply
  (U₁.val * U₂.val) i i = 1 := by
-- proof
  simp only [mul_apply]
  rw [Finset.sum_eq_single i]
  ·
    simp [h₀.1 i, h₁.1 i]
  ·
    intro b _ hbi
    if h : i.val < b.val then
      simp [h₁.2 b i h]
    else
      simp [h₀.2 i b (by omega)]
  ·
    intro h; exact absurd (Finset.mem_univ i) h

/--
[upper_unip_mul_below](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
private lemma upper_unip_mul_below
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {U₁ U₂ : GL (Fin n) C.k}
  {i j : Fin n}
-- given
  (h₀ : U₁ ∈ UpperUnipGLn C n)
  (h₁ : U₂ ∈ UpperUnipGLn C n)
  (h₂ : i.val > j.val) :
-- imply
  (U₁.val * U₂.val) i j = 0 := by
-- proof
  simp only [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  if h : k.val > j.val then
    simp [h₁.2 k j h]
  else
    have hik : i.val > k.val := lt_of_le_of_lt (not_lt.mp h) h₂
    simp [h₀.2 i k hik]

/--
[iwahori_decomp_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnUniqueness.lean)
-/
@[simp]
private lemma iwahori_decomp_unique
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {u_lo d_diag u_up v_lo e_diag v_up : GL (Fin n) C.k}
-- given
  (h₀ : u_lo ∈ LowerUnipGLn C n ∩ IwahoriGLn C n)
  (h₁ : d_diag ∈ DiagGLn C n ∩ IwahoriGLn C n)
  (h₂ : u_up ∈ UpperUnipGLn C n ∩ IwahoriGLn C n)
  (h₃ : v_lo ∈ LowerUnipGLn C n ∩ IwahoriGLn C n)
  (h₄ : e_diag ∈ DiagGLn C n ∩ IwahoriGLn C n)
  (h₅ : v_up ∈ UpperUnipGLn C n ∩ IwahoriGLn C n)
  (h₆ : u_lo * d_diag * u_up = v_lo * e_diag * v_up) :
-- imply
  u_lo = v_lo ∧ d_diag = e_diag ∧ u_up = v_up := by
-- proof
  have hul : u_lo ∈ LowerUnipGLn C n := h₀.1
  have hdd : d_diag ∈ DiagGLn C n := h₁.1
  have huu : u_up ∈ UpperUnipGLn C n := h₂.1
  have hvl : v_lo ∈ LowerUnipGLn C n := h₃.1
  have hee : e_diag ∈ DiagGLn C n := h₄.1
  have hvu : v_up ∈ UpperUnipGLn C n := h₅.1
  have hmul_left : v_lo⁻¹ * u_lo * d_diag * u_up = e_diag * v_up := by
    have := h₆
    calc
      _ = v_lo⁻¹ * u_lo * d_diag * u_up := rfl
      _ = v_lo⁻¹ * (u_lo * d_diag * u_up) := by group
      _ = v_lo⁻¹ * (v_lo * e_diag * v_up) := by rw [h₆]
      _ = e_diag * v_up := by group
  have hmul_right : v_lo⁻¹ * u_lo * d_diag = e_diag * v_up * u_up⁻¹ := calc
    _ = v_lo⁻¹ * u_lo * d_diag := rfl
    _ = v_lo⁻¹ * u_lo * d_diag * u_up * u_up⁻¹ := by group
    _ = e_diag * v_up * u_up⁻¹ := by rw [hmul_left]
  have hLW : v_lo⁻¹ * u_lo = e_diag * (v_up * u_up⁻¹) * d_diag⁻¹ := calc
    _ = v_lo⁻¹ * u_lo := rfl
    _ = v_lo⁻¹ * u_lo * d_diag * d_diag⁻¹ := by group
    _ = e_diag * v_up * u_up⁻¹ * d_diag⁻¹ := by rw [hmul_right]
    _ = e_diag * (v_up * u_up⁻¹) * d_diag⁻¹ := by group
  have hentry : ∀ i j : Fin n,
    (v_lo⁻¹ * u_lo).val i j = (e_diag * (v_up * u_up⁻¹) * d_diag⁻¹).val i j := by
    intro i j
    have := congr_arg (·.val i j) hLW
    simpa using this
  have hLHS_val : (v_lo⁻¹ * u_lo).val = v_lo⁻¹.val * u_lo.val := Units.val_mul _ _
  have hd_eq_e : d_diag = e_diag := by
    ext1; ext i j
    if hij : i = j then
      subst hij
      have hLHS_diag : (v_lo⁻¹ * u_lo).val i i = 1 := by
        rw [hLHS_val]
        exact lower_unip_mul_diag (L₁ := v_lo⁻¹) (L₂ := u_lo)
          ⟨fun i => lower_unip_inv_diag (L := v_lo) hvl,
            fun i j hij => lower_unip_inv_above (L := v_lo) hvl hij⟩ hul
      have hW_diag : (v_up * u_up⁻¹).val i i = 1 := by
        show (v_up.val * u_up⁻¹.val) i i = 1
        exact upper_unip_mul_diag (U₁ := v_up) (U₂ := u_up⁻¹) hvu
          ⟨fun i => upper_unip_inv_diag (U := u_up) huu,
            fun i j hij => upper_unip_inv_below (U := u_up) huu hij⟩
      have hRHS_diag : (e_diag * (v_up * u_up⁻¹) * d_diag⁻¹).val i i =
        e_diag.val i i * (d_diag.val i i)⁻¹ := by
        show (e_diag.val * (v_up * u_up⁻¹).val * d_diag⁻¹.val) i i =
          e_diag.val i i * (d_diag.val i i)⁻¹
        rw [mul_diag_entry (d := d_diag⁻¹) (diag_inv_mem (d := d_diag) hdd)]
        rw [main (d := e_diag) hee]
        rw [hW_diag, mul_one, diag_inv_entry (d := d_diag) hdd]
      have h1 := hentry i i
      rw [hLHS_diag, hRHS_diag] at h1
      have hne : d_diag.val i i ≠ 0 := diag_entry_ne_zero (d := d_diag) hdd
      field_simp at h1
      exact h1
    else
      have hd_off := hdd i j hij
      have he_off := hee i j hij
      rw [he_off, hd_off]
  subst hd_eq_e
  have hLHS_is_one : v_lo⁻¹ * u_lo = 1 := by
    ext1; ext i j
    simp only [Units.val_one, one_apply]
    split_ifs with hij
    ·
      subst hij
      simp only [Units.val_mul]
      exact lower_unip_mul_diag (L₁ := v_lo⁻¹) (L₂ := u_lo)
        ⟨fun i => lower_unip_inv_diag (L := v_lo) hvl,
          fun i j hij => lower_unip_inv_above (L := v_lo) hvl hij⟩ hul
    ·
      if h : i.val < j.val then
        simp only [Units.val_mul]
        exact lower_unip_mul_above (L₁ := v_lo⁻¹) (L₂ := u_lo) (i := i) (j := j)
          ⟨fun i => lower_unip_inv_diag (L := v_lo) hvl,
            fun i j hij => lower_unip_inv_above (L := v_lo) hvl hij⟩ hul h
      else
        apply Eq.trans (hentry i j)
        show (d_diag.val * (v_up * u_up⁻¹).val * d_diag⁻¹.val) i j = 0
        rw [mul_diag_entry (d := d_diag⁻¹) (diag_inv_mem (d := d_diag) hdd)]
        rw [main (d := d_diag) hdd]
        have hW_below : (v_up * u_up⁻¹).val i j = 0 := by
          show (v_up.val * u_up⁻¹.val) i j = 0
          exact upper_unip_mul_below (U₁ := v_up) (U₂ := u_up⁻¹) (i := i) (j := j) hvu
            ⟨fun i => upper_unip_inv_diag (U := u_up) huu,
              fun i j hij => upper_unip_inv_below (U := u_up) huu hij⟩ (by omega)
        rw [hW_below]; ring
  have hu_lo_eq : u_lo = v_lo := by
    have := hLHS_is_one
    calc
      _ = v_lo * (v_lo⁻¹ * u_lo) := by group
      _ = v_lo * 1 := by rw [this]
      _ = v_lo := by group
  have hRHS_is_one : d_diag * (v_up * u_up⁻¹) * d_diag⁻¹ = 1 := by
    rw [← hLW, hLHS_is_one]
  refine ⟨hu_lo_eq, rfl, (mul_inv_eq_one.mp ?_).symm⟩
  calc
    _ = v_up * u_up⁻¹ := rfl
    _ = d_diag⁻¹ * (d_diag * (v_up * u_up⁻¹) * d_diag⁻¹) * d_diag := by group
    _ = d_diag⁻¹ * 1 * d_diag := by rw [hRHS_is_one]
    _ = 1 := by group


-- created on 2026-10-23
-- updated on 2026-12-20
