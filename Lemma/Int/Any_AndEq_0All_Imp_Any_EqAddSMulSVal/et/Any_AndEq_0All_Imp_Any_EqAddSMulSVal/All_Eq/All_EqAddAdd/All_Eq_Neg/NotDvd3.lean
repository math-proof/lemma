import Mathlib
import Initialize.Tactic.Attr.Basic


abbrev V (M : ℕ) : Type := ZMod M × ZMod M

/--
[AddCommGroup_exists_torsionBy_coords_of_dicyclic_relations](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AddCommGroup_exists_torsionBy_coords_of_dicyclic_relations.lean)
-/

def resT
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (φ : A →+ A) : Submodule.torsionBy ℤ A M →+ Submodule.torsionBy ℤ A M where
  toFun t := ⟨φ t, by
    rw [Submodule.mem_torsionBy_iff]
    have := t.2
    rw [Submodule.mem_torsionBy_iff] at this
    rw [← map_zsmul, this, map_zero]⟩
  map_zero' := by ext; simp
  map_add' s t := by ext; simp

def toV
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
  (φ : A →+ A) : V M →+ V M :=
  e.symm.toAddMonoidHom.comp ((resT φ).comp e.toAddMonoidHom)

def Q
  {R : Type*} [CommRing R] (h₅ h₆ h₇ h₈ x y : R) : R :=
  h₆ * x * x + (h₈ - h₅) * x * y - h₇ * y * y

private lemma  nsmul_V
  {M : ℕ}
  [NeZero M]
  (n : ℕ) (v : V M) : n • v = ((n : ZMod M) * v.1, (n : ZMod M) * v.2) := by
  ext <;> simp [nsmul_eq_mul]

private lemma  val_nsmul_V
  {M : ℕ}
  [NeZero M]
  (u : ZMod M) (v : V M) : u.val • v = (u * v.1, u * v.2) := by
  rw [nsmul_V, ZMod.natCast_zmod_val]

private lemma  eq_val_smul_add
  {M : ℕ}
  [NeZero M]
  (v : V M) : v = v.1.val • ((1 : ZMod M), (0 : ZMod M)) + v.2.val • ((0 : ZMod M), (1 : ZMod M)) := by
  rw [val_nsmul_V, val_nsmul_V]; ext <;> simp

private lemma  apply_eq
    {M : ℕ}
    [NeZero M]
    (ψ : V M →+ V M) (h₀ h₁ : V M) (h₂ : ψ (1, 0) = h₀) (h₃ : ψ (0, 1) = h₁) (v : V M) :
    ψ v = (v.1 * h₀.1 + v.2 * h₁.1, v.1 * h₀.2 + v.2 * h₁.2) := by
  conv_lhs => rw [eq_val_smul_add v]
  rw [map_add, map_nsmul, map_nsmul, h₂, h₃, val_nsmul_V, val_nsmul_V]
  rfl

@[simp] theorem coe_resT
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (φ : A →+ A) (t : Submodule.torsionBy ℤ A M) : ((resT φ t : _) : A) = φ t := rfl

private lemma  toV_apply
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
  (φ : A →+ A) (v : V M) : toV e φ v = e.symm (resT φ (e v)) := rfl

private lemma  e_toV
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
  (φ : A →+ A) (v : V M) : e (toV e φ v) = resT φ (e v) := by
  rw [toV_apply, AddEquiv.apply_symm_apply]

private lemma  coe_e_toV
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
  (φ : A →+ A) (v : V M) : ((e (toV e φ v) : _) : A) = φ (e v) := by
  rw [e_toV]; rfl

private lemma  toV_toV
  {M : ℕ}
  [NeZero M]
  {A : Type*}
  [AddCommGroup A]
  (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
  (φ χ : A →+ A) (v : V M) : toV e φ (toV e χ v) = e.symm (resT φ (resT χ (e v))) := by
  rw [toV_apply, e_toV]

private lemma  coords_of_isUnit
    {M : ℕ}
    [NeZero M]
    {A : Type*}
    [AddCommGroup A]
    (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
    (φ : A →+ A) (w : V M)
    (h₄ : IsUnit (w.1 * (toV e φ w).2 - w.2 * (toV e φ w).1)) :
    ∃ P : A, (M : ℤ) • P = 0 ∧ ∀ T : A, (M : ℤ) • T = 0 →
      ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • φ P = T := by
  set f : V M := toV e φ w with hf
  set P : A := ((e w : _) : A) with hP
  have hPmem : (M : ℤ) • P = 0 := by
    have := (e w).2
    rw [Submodule.mem_torsionBy_iff] at this
    exact this

  let L : V M → V M := fun c => c.1.val • w + c.2.val • f
  have hL : ∀ c, L c = (c.1 * w.1 + c.2 * f.1, c.1 * w.2 + c.2 * f.2) := by
    intro c
    show c.1.val • w + c.2.val • f = _
    rw [val_nsmul_V, val_nsmul_V]; rfl
  have hLinj : Function.Injective L := by
    intro c d hcd
    rw [hL, hL, Prod.mk.injEq] at hcd
    obtain ⟨h₃, h2⟩ := hcd
    have e1 : (c.1 - d.1) * (w.1 * f.2 - w.2 * f.1) = 0 := by linear_combination f.2 * h₃ - f.1 * h2
    have e2 : (c.2 - d.2) * (w.1 * f.2 - w.2 * f.1) = 0 := by linear_combination -w.2 * h₃ + w.1 * h2
    rw [h₄.mul_left_eq_zero, sub_eq_zero] at e1 e2
    exact Prod.ext e1 e2
  have hLsurj : Function.Surjective L := Finite.injective_iff_surjective.mp hLinj

  have he : ∀ c : V M, ((e (L c) : _) : A) = c.1.val • P + c.2.val • φ P := by
    intro c
    show ((e (c.1.val • w + c.2.val • f) : _) : A) = _
    rw [map_add, map_nsmul, map_nsmul, Submodule.coe_add, AddSubmonoidClass.coe_nsmul,
      AddSubmonoidClass.coe_nsmul, hf, coe_e_toV]
  refine ⟨P, hPmem, fun T hT => ?_⟩
  have hTmem : T ∈ Submodule.torsionBy ℤ A M := by rw [Submodule.mem_torsionBy_iff]; exact hT
  obtain ⟨c, hc⟩ := hLsurj (e.symm ⟨T, hTmem⟩)
  refine ⟨c, ?_, fun d hd => ?_⟩
  · show c.1.val • P + c.2.val • φ P = T
    rw [← he, hc, AddEquiv.apply_symm_apply]
  · apply hLinj
    apply e.injective
    apply Subtype.ext
    rw [he, he, hd, ← he, hc, AddEquiv.apply_symm_apply]

private lemma  det_eq_Q
    {M : ℕ}
    [NeZero M]
    (ψ : V M →+ V M) (h₀ h₁ : V M) (h₂ : ψ (1, 0) = h₀) (h₃ : ψ (0, 1) = h₁) (w : V M) :
    w.1 * (ψ w).2 - w.2 * (ψ w).1 = Q h₀.1 h₀.2 h₁.1 h₁.2 w.1 w.2 := by
  rw [apply_eq ψ h₀ h₁ h₂ h₃, Q]
  ring

private lemma  map_Q
    {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) (h₅ h₆ h₇ h₈ x y : R) :
    π (Q h₅ h₆ h₇ h₈ x y) = Q (π h₅) (π h₆) (π h₇) (π h₈) (π x) (π y) := by
  simp [Q, map_sub, map_mul, map_add]

private lemma  exists_isUnit_Q
    {M : ℕ}
    [NeZero M]
    (h₅ h₆ h₇ h₈ : ZMod M)
    (h₉ : ∀ (p : ℕ) (_hp : p.Prime) (hpM : p ∣ M),
      ¬ ((ZMod.castHom hpM (ZMod p)) h₆ = 0 ∧ (ZMod.castHom hpM (ZMod p)) h₇ = 0 ∧
          (ZMod.castHom hpM (ZMod p)) h₅ = (ZMod.castHom hpM (ZMod p)) h₈)) :
    ∃ x y : ZMod M, IsUnit (Q h₅ h₆ h₇ h₈ x y) := by
  classical

  have htest : ∀ p : ℕ, ∃ v : ℕ × ℕ, ∀ (hp : p.Prime) (hpM : p ∣ M),
      (ZMod.castHom hpM (ZMod p)) (Q h₅ h₆ h₇ h₈ (v.1 : ZMod M) (v.2 : ZMod M)) ≠ 0 := by
    intro p
    by_cases hp : p.Prime ∧ p ∣ M
    · obtain ⟨hp, hpM⟩ := hp
      set π := ZMod.castHom hpM (ZMod p) with hπ
      by_contra hcon
      push Not at hcon
      obtain ⟨_, _, h10⟩ := hcon (1, 0)
      obtain ⟨_, _, h01⟩ := hcon (0, 1)
      obtain ⟨_, _, h11⟩ := hcon (1, 1)
      rw [map_Q] at h10 h01 h11
      simp only [Nat.cast_one, Nat.cast_zero, map_one, map_zero] at h10 h01 h11
      simp only [Q] at h10 h01 h11
      apply h₉ p hp hpM
      refine ⟨?_, ?_, ?_⟩
      · linear_combination h10
      · linear_combination -h01
      · linear_combination h10 + h01 - h11
    · exact ⟨(0, 0), fun hp' hpM' => absurd ⟨hp', hpM'⟩ hp⟩
  choose pick hpick using htest

  set t : Finset ℕ := M.primeFactors with ht
  have hs : ∀ i ∈ t, (id i : ℕ) ≠ 0 := fun i hi => (Nat.prime_of_mem_primeFactors hi).ne_zero
  have hpw : (t : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj)).mpr hij
  obtain ⟨X, hX⟩ := Nat.chineseRemainderOfFinset (fun p => (pick p).1) id t hs hpw
  obtain ⟨Y, hY⟩ := Nat.chineseRemainderOfFinset (fun p => (pick p).2) id t hs hpw
  refine ⟨(X : ZMod M), (Y : ZMod M), ?_⟩
  set z := Q h₅ h₆ h₇ h₈ (X : ZMod M) (Y : ZMod M) with hz
  rw [← ZMod.natCast_zmod_val z]
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply Nat.coprime_of_dvd
  intro k hk hkz hkM
  have hkt : k ∈ t := Nat.mem_primeFactors.mpr ⟨hk, hkM, NeZero.ne M⟩
  set π := ZMod.castHom hkM (ZMod k) with hπ
  have h₃ : π z = 0 := by
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hkz
  have hXk : π (X : ZMod M) = ((pick k).1 : ZMod k) := by
    rw [map_natCast]
    have hh := hX k hkt
    simp only [id] at hh
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  have hYk : π (Y : ZMod M) = ((pick k).2 : ZMod k) := by
    rw [map_natCast]
    have hh := hY k hkt
    simp only [id] at hh
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  have h2 : π z = π (Q h₅ h₆ h₇ h₈ ((pick k).1 : ZMod M) ((pick k).2 : ZMod M)) := by
    rw [hz, map_Q, map_Q, hXk, hYk, map_natCast, map_natCast]
  exact hpick k hk hkM (h2 ▸ h₃)

private lemma  not_scalar
    {p : ℕ} [Fact p.Prime] (q : (3 : ZMod p) ≠ 0)
    (r u₀ u₁ u₂ h₅ h₆ h₇ h₈ : ZMod p)
    (u₃ : r * r + u₀ * u₁ = -1) (u₄ : r * u₀ + u₀ * u₂ = 0)
    (u₅ : u₁ * r + u₂ * u₁ = 0) (u₆ : u₁ * u₀ + u₂ * u₂ = -1)
    (u₇ : h₅ * h₅ + h₆ * h₇ + h₅ + 1 = 0) (u₈ : h₅ * h₆ + h₆ * h₈ + h₆ = 0)
    (u₉ : h₇ * h₅ + h₈ * h₇ + h₇ = 0) (v₀ : h₇ * h₆ + h₈ * h₈ + h₈ + 1 = 0)
    (v₁ : h₅ * r + h₆ * u₁ = (r * h₅ + u₀ * h₇) * h₅ + (r * h₆ + u₀ * h₈) * h₇)
    (v₂ : h₅ * u₀ + h₆ * u₂ = (r * h₅ + u₀ * h₇) * h₆ + (r * h₆ + u₀ * h₈) * h₈)
    (v₃ : h₇ * r + h₈ * u₁ = (u₁ * h₅ + u₂ * h₇) * h₅ + (u₁ * h₆ + u₂ * h₈) * h₇)
    (v₄ : h₇ * u₀ + h₈ * u₂ = (u₁ * h₅ + u₂ * h₇) * h₆ + (u₁ * h₆ + u₂ * h₈) * h₈) :
    ¬ (h₆ = 0 ∧ h₇ = 0 ∧ h₅ = h₈) ∧ ¬ (u₀ = 0 ∧ u₁ = 0 ∧ r = u₂) := by
  have v₇ : ¬ (h₆ = 0 ∧ h₇ = 0 ∧ h₅ = h₈) := by
    rintro ⟨h01, h10, hd⟩
    subst h01 h10
    subst hd

    have E1 : h₅ * r - h₅ * h₅ * r = 0 := by linear_combination v₁
    have E3 : h₅ * u₁ - h₅ * h₅ * u₁ = 0 := by linear_combination v₃
    have hk : h₅ * h₅ - h₅ = 0 := by
      linear_combination (h₅ * h₅ - h₅) * u₃ + r * E1 + u₀ * E3
    apply q
    linear_combination (3 - 2 * h₅) * u₇ + (2 * h₅ + 1) * hk
  refine ⟨v₇, ?_⟩
  rintro ⟨h01, h10, hd⟩
  subst h01 h10
  subst hd

  have S1 : h₅ - (h₅ * h₅ + h₆ * h₇) = 0 := by
    linear_combination -r * v₁ + (h₅ - (h₅ * h₅ + h₆ * h₇)) * u₃
  have S2 : h₆ - (h₅ * h₆ + h₆ * h₈) = 0 := by
    linear_combination -r * v₂ + (h₆ - (h₅ * h₆ + h₆ * h₈)) * u₃
  have S3 : h₇ - (h₇ * h₅ + h₈ * h₇) = 0 := by
    linear_combination -r * v₃ + (h₇ - (h₇ * h₅ + h₈ * h₇)) * u₃
  have S4 : h₈ - (h₇ * h₆ + h₈ * h₈) = 0 := by
    linear_combination -r * v₄ + (h₈ - (h₇ * h₆ + h₈ * h₈)) * u₃
  have F1 : 2 * h₅ + 1 = 0 := by linear_combination u₇ + S1
  have F2 : 2 * h₆ = 0 := by linear_combination u₈ + S2
  have F3 : 2 * h₇ = 0 := by linear_combination u₉ + S3
  have F4 : 2 * h₈ + 1 = 0 := by linear_combination v₀ + S4
  by_cases h2 : (2 : ZMod p) = 0
  · have : (1 : ZMod p) = 0 := by linear_combination F1 - h₅ * h2
    exact one_ne_zero this
  · apply v₇
    refine ⟨(mul_eq_zero.mp F2).resolve_left h2, (mul_eq_zero.mp F3).resolve_left h2, ?_⟩
    have : 2 * (h₅ - h₈) = 0 := by linear_combination F1 - F4
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)

private lemma  main_aux
    {M : ℕ}
    [NeZero M]
    {A : Type*}
    [AddCommGroup A]
    (v₅ : ¬ 3 ∣ M) (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
    (α β : A →+ A) (v₆ : ∀ T, α (α T) = -T) (v₇ : ∀ T, β (β T) + β T + T = 0)
    (v₈ : ∀ T, α (β T) = β (β (α T))) :
    (∃ P : A, (M : ℤ) • P = 0 ∧ ∀ T : A, (M : ℤ) • T = 0 →
      ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • β P = T) ∧
    (∃ P : A, (M : ℤ) • P = 0 ∧ ∀ T : A, (M : ℤ) • T = 0 →
      ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • α P = T) := by
  set αV := toV e α with hαVdef
  set βV := toV e β with hβVdef

  have rαα : ∀ t : Submodule.torsionBy ℤ A M, resT α (resT α t) = -t := fun t =>
    Subtype.ext (by simp [v₆])
  have rββ : ∀ t : Submodule.torsionBy ℤ A M, resT β (resT β t) + resT β t + t = 0 := fun t =>
    Subtype.ext (by simp [v₇])
  have rαβ : ∀ t : Submodule.torsionBy ℤ A M, resT α (resT β t) = resT β (resT β (resT α t)) := fun t =>
    Subtype.ext (by simp [v₈])
  have hαV : ∀ v, αV (αV v) = -v := fun v => by
    rw [hαVdef, toV_toV, rαα, map_neg, AddEquiv.symm_apply_apply]
  have hβV : ∀ v, βV (βV v) + βV v + v = 0 := fun v => by
    rw [hβVdef, toV_toV, toV_apply]
    apply e.injective
    rw [map_add, map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_zero]
    exact rββ (e v)
  have hαβV : ∀ v, αV (βV v) = βV (βV (αV v)) := fun v => by
    rw [hαVdef, hβVdef, toV_toV, toV_apply, toV_toV, AddEquiv.apply_symm_apply, rαβ]

  obtain ⟨r, u₀, ha0⟩ : ∃ r u₀ : ZMod M, αV (1, 0) = (r, u₀) := ⟨_, _, rfl⟩
  obtain ⟨u₁, u₂, ha1⟩ : ∃ u₁ u₂ : ZMod M, αV (0, 1) = (u₁, u₂) := ⟨_, _, rfl⟩
  obtain ⟨h₅, h₆, hb0⟩ : ∃ h₅ h₆ : ZMod M, βV (1, 0) = (h₅, h₆) := ⟨_, _, rfl⟩
  obtain ⟨h₇, h₈, hb1⟩ : ∃ h₇ h₈ : ZMod M, βV (0, 1) = (h₇, h₈) := ⟨_, _, rfl⟩
  have eA := apply_eq αV _ _ ha0 ha1
  have eB := apply_eq βV _ _ hb0 hb1

  have hA := hαV (1, 0)
  have hA' := hαV (0, 1)
  have hB := hβV (1, 0)
  have hB' := hβV (0, 1)
  have hC := hαβV (1, 0)
  have hC' := hαβV (0, 1)
  simp only [eA, eB, Prod.mk.injEq, Prod.neg_mk, Prod.mk_add_mk, Prod.mk_eq_zero, one_mul, zero_mul,
    add_zero, zero_add, neg_zero] at hA hA' hB hB' hC hC'
  obtain ⟨u₃, u₄⟩ := hA
  obtain ⟨u₅, u₆⟩ := hA'
  obtain ⟨u₇, u₈⟩ := hB
  obtain ⟨u₉, v₀⟩ := hB'
  obtain ⟨v₁, v₂⟩ := hC
  obtain ⟨v₃, v₄⟩ := hC'

  have h₉ : ∀ (p : ℕ) (hp : p.Prime) (hpM : p ∣ M),
      ¬ ((ZMod.castHom hpM (ZMod p)) h₆ = 0 ∧ (ZMod.castHom hpM (ZMod p)) h₇ = 0 ∧
          (ZMod.castHom hpM (ZMod p)) h₅ = (ZMod.castHom hpM (ZMod p)) h₈) ∧
      ¬ ((ZMod.castHom hpM (ZMod p)) u₀ = 0 ∧ (ZMod.castHom hpM (ZMod p)) u₁ = 0 ∧
          (ZMod.castHom hpM (ZMod p)) r = (ZMod.castHom hpM (ZMod p)) u₂) := by
    intro p hp hpM
    have : Fact p.Prime := ⟨hp⟩
    set π := ZMod.castHom hpM (ZMod p) with hπ
    have q : (3 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'
      subst this
      exact v₅ hpM
    have m := fun (x y : ZMod M) (h : x = y) => congrArg π h
    refine not_scalar q (π r) (π u₀) (π u₁) (π u₂) (π h₅) (π h₆) (π h₇) (π h₈)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [map_add, map_mul, map_neg, map_one] using m _ _ u₃
    · simpa only [map_add, map_mul, map_zero] using m _ _ u₄
    · simpa only [map_add, map_mul, map_zero] using m _ _ u₅
    · simpa only [map_add, map_mul, map_neg, map_one] using m _ _ u₆
    · simpa only [map_add, map_mul, map_one, map_zero] using m _ _ u₇
    · simpa only [map_add, map_mul, map_zero] using m _ _ u₈
    · simpa only [map_add, map_mul, map_zero] using m _ _ u₉
    · simpa only [map_add, map_mul, map_one, map_zero] using m _ _ v₀
    · simpa only [map_add, map_mul] using m _ _ v₁
    · simpa only [map_add, map_mul] using m _ _ v₂
    · simpa only [map_add, map_mul] using m _ _ v₃
    · simpa only [map_add, map_mul] using m _ _ v₄
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, h₄⟩ := exists_isUnit_Q h₅ h₆ h₇ h₈ (fun p hp hpM => (h₉ p hp hpM).1)
    refine coords_of_isUnit e β (x, y) ?_
    rw [← hβVdef, det_eq_Q βV _ _ hb0 hb1]
    exact h₄
  · obtain ⟨x, y, h₄⟩ := exists_isUnit_Q r u₀ u₁ u₂ (fun p hp hpM => (h₉ p hp hpM).2)
    refine coords_of_isUnit e α (x, y) ?_
    rw [← hαVdef, det_eq_Q αV _ _ ha0 ha1]
    exact h₄


@[path]
private lemma main
  [AddCommGroup A]
  {M : ℕ} [NeZero M]
  {α β : A →+ A}
-- given
  (v₅ : ¬ 3 ∣ M)
  (e : ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ A M)
  (v₆ : ∀ T, α (α T) = -T)
  (v₇ : ∀ T, β (β T) + β T + T = 0)
  (v₈ : ∀ T, α (β T) = β (β (α T))) :
-- imply
  (∃ P : A, (M : ℤ) • P = 0 ∧ ∀ T : A, (M : ℤ) • T = 0 →
      ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • β P = T) ∧
    (∃ P : A, (M : ℤ) • P = 0 ∧ ∀ T : A, (M : ℤ) • T = 0 →
      ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • α P = T) :=
-- proof
  main_aux v₅ e α β v₆ v₇ v₈


-- created on 2026-10-09
-- updated on 2026-12-31
