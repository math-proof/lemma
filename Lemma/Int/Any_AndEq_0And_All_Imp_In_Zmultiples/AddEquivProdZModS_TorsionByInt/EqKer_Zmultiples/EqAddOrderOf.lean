import Initialize.Tactic.Attr.Basic


/--
[AddMonoidHom_exists_addOrderOf_apply_eq_forall_apply_mem_zmultiples_of_ker_eq_zmultiples](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AddMonoidHom_exists_addOrderOf_apply_eq_forall_apply_mem_zmultiples_of_ker_eq_zmultiples.lean)
-/

private lemma  exists_compl {N : ℕ} [NeZero N] (v : ZMod N × ZMod N) (h₀ : addOrderOf v = N) :
  ∃ w : ZMod N × ZMod N, (∀ x : ZMod N × ZMod N, ∃ m n : ℤ, x = m • v + n • w) ∧
    ∀ k m : ℤ, k • v = m • w → (m : ZMod N) = 0 := by

  set a₀ : ℤ := (v.1.val : ℤ) with ha₀
  set b₀ : ℤ := (v.2.val : ℤ) + N with hb₀
  have hb₀ne : b₀ ≠ 0 := by
    have : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hg : 0 < Int.gcd a₀ b₀ := Int.gcd_pos_iff.2 (Or.inr hb₀ne)
  set g : ℕ := Int.gcd a₀ b₀ with hgdef
  set a' : ℤ := a₀ / g with ha'def
  set b' : ℤ := b₀ / g with hb'def
  have ha' : a' * g = a₀ := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hb' : b' * g = b₀ := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hcop : Int.gcd a' b' = 1 := Int.gcd_div_gcd_div_gcd hg
  set s : ℤ := Int.gcdA a' b'
  set t : ℤ := Int.gcdB a' b'
  have hbez : a' * s + b' * t = 1 := by
    have h := Int.gcd_eq_gcd_ab a' b'
    rw [hcop] at h
    exact_mod_cast h.symm
  have hbezR : (a' : ZMod N) * s + (b' : ZMod N) * t = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod N) hbez
  have hv1 : v.1 = (g : ZMod N) * (a' : ZMod N) := by
    have h1 : ((a₀ : ℤ) : ZMod N) = v.1 := by simp [ha₀]
    rw [← h1, ← ha']; push_cast; ring
  have hv2 : v.2 = (g : ZMod N) * (b' : ZMod N) := by
    have h2 : ((b₀ : ℤ) : ZMod N) = v.2 := by simp [hb₀]
    rw [← h2, ← hb']; push_cast; ring
  set u : ZMod N × ZMod N := ((a' : ZMod N), (b' : ZMod N)) with hu
  set w : ZMod N × ZMod N := (((-t : ℤ) : ZMod N), ((s : ℤ) : ZMod N)) with hw
  have hvu : v = (g : ℤ) • u := by
    ext <;> simp [hu, hv1, hv2, zsmul_eq_mul]

  have hNu : N • u = 0 := by
    ext <;> simp [hu, nsmul_eq_mul]
  have hle : AddSubgroup.zmultiples v ≤ AddSubgroup.zmultiples u :=
    AddSubgroup.zmultiples_le_of_mem (hvu ▸ AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples u) _)
  have hcard : Nat.card (AddSubgroup.zmultiples u) ≤ Nat.card (AddSubgroup.zmultiples v) := by
    rw [Nat.card_zmultiples, Nat.card_zmultiples, h₀]
    exact Nat.le_of_dvd (NeZero.pos N) (addOrderOf_dvd_of_nsmul_eq_zero hNu)
  have heq : AddSubgroup.zmultiples v = AddSubgroup.zmultiples u :=
    AddSubgroup.eq_of_le_of_card_ge hle hcard
  have humem : u ∈ AddSubgroup.zmultiples v := heq ▸ AddSubgroup.mem_zmultiples u
  obtain ⟨k₀, hk₀⟩ := AddSubgroup.mem_zmultiples_iff.1 humem
  refine ⟨w, fun x => ?_, fun k m hkm => ?_⟩
  ·
    obtain ⟨α, hα⟩ := ZMod.intCast_surjective (s * x.1 + t * x.2 : ZMod N)
    obtain ⟨β, hβ⟩ := ZMod.intCast_surjective (-b' * x.1 + a' * x.2 : ZMod N)
    refine ⟨α * k₀, β, ?_⟩
    rw [← smul_smul, hk₀, hu, hw, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    ·
      simp only [zsmul_eq_mul, hα, hβ]
      push_cast
      linear_combination -x.1 * hbezR
    ·
      simp only [zsmul_eq_mul, hα, hβ]
      linear_combination -x.2 * hbezR
  ·
    rw [hvu, smul_smul, hu, hw, Prod.smul_mk, Prod.smul_mk, Prod.mk.injEq] at hkm
    obtain ⟨h1, h2⟩ := hkm
    simp only [zsmul_eq_mul] at h1 h2
    push_cast at h1 h2
    linear_combination -(m : ZMod N) * hbezR + (b' : ZMod N) * h1 - (a' : ZMod N) * h2


@[path]
private lemma main
  [AddCommGroup A] [AddCommGroup B]
  {N : ℕ} [NeZero N]
  {Q : A}
  {φ : A →+ B}
-- given
  (h₁ : addOrderOf Q = N)
  (h₂ : φ.ker = AddSubgroup.zmultiples Q)
  (e : AddEquiv (ZMod N × ZMod N) (Submodule.torsionBy ℤ A N)) :
-- imply
  ∃ R : A, N • R = 0 ∧ addOrderOf (φ R) = N ∧
      ∀ P : A, N • P = 0 → φ P ∈ AddSubgroup.zmultiples (φ R) := by
-- proof
  classical
  have hQN : N • Q = 0 := h₁ ▸ addOrderOf_nsmul_eq_zero Q
  have memT : ∀ P : A, P ∈ Submodule.torsionBy ℤ A N ↔ N • P = 0 := fun P => by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  let ι : ZMod N × ZMod N →+ A :=
    (Submodule.torsionBy ℤ A N).subtype.toAddMonoidHom.comp e.toAddMonoidHom
  have hιapply : ∀ x, ι x = (e x : A) := fun _ => rfl
  have hι : Function.Injective ι := fun x y h => e.injective (Subtype.val_injective h)
  have hιN : ∀ x, N • ι x = 0 := fun x => (memT _).1 (e x).2
  have hιsurj : ∀ P : A, N • P = 0 → ∃ x, ι x = P := fun P hP =>
    ⟨e.symm ⟨P, (memT P).2 hP⟩, by rw [hιapply, AddEquiv.apply_symm_apply]⟩
  obtain ⟨v, hvQ⟩ := hιsurj Q hQN
  have hvord : addOrderOf v = N := by rw [← addOrderOf_injective ι hι v, hvQ, h₁]
  obtain ⟨w, hspan, hindep⟩ := exists_compl v hvord
  have hφQ : φ Q = 0 := by
    rw [← AddMonoidHom.mem_ker, h₂]; exact AddSubgroup.mem_zmultiples Q
  refine ⟨ι w, hιN w, ?_, ?_⟩
  ·
    refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero ?_) ?_
    · rw [← map_nsmul, hιN, map_zero]
    ·
      set m := addOrderOf (φ (ι w)) with hm
      have h1 : φ (m • ι w) = 0 := by rw [map_nsmul]; exact addOrderOf_nsmul_eq_zero _
      rw [← AddMonoidHom.mem_ker, h₂, AddSubgroup.mem_zmultiples_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2 : ι (k • v) = ι ((m : ℤ) • w) := by
        rw [map_zsmul, map_zsmul, hvQ, hk, natCast_zsmul]
      have h3 := hindep k m (hι h2)
      rw [Int.cast_natCast] at h3
      exact (CharP.cast_eq_zero_iff (ZMod N) N m).1 h3
  ·
    intro P hP
    obtain ⟨x, rfl⟩ := hιsurj P hP
    obtain ⟨m, n, rfl⟩ := hspan x
    rw [map_add, map_zsmul, map_zsmul, hvQ, map_add, map_zsmul, map_zsmul, hφQ, smul_zero, zero_add]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) n


-- created on 2026-10-09
-- updated on 2026-12-30
