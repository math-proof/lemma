module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Def.v1.Atlas.ProjectionTheory.code.FourierBoundFF
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.dupNamespace false
open FourierBound


/--
[piSlope_pair_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma main
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ₁ θ₂ : F}
-- given
  (h_ne : θ₁ ≠ θ₂) :
-- imply
  Function.Injective (fun p : F × F => (piSlope θ₁ p, piSlope θ₂ p)) := by
-- proof
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [piSlope, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hy : (θ₁ - θ₂) * (y₁ - y₂) = 0 := by linear_combination h1 - h2
  have heqy : y₁ = y₂ := by
    obtain h | h := mul_eq_zero.mp hy
    · exact absurd h (sub_ne_zero.mpr h_ne)
    · exact sub_eq_zero.mp h
  exact Prod.ext (by linear_combination h1 - θ₁ * heqy) heqy

/--
[piSlope_pair_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma piSlope_pair_bijective_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ₁ θ₂ : F}
-- given
  (h_ne : θ₁ ≠ θ₂) :
-- imply
  Function.Bijective (fun p : F × F => (piSlope θ₁ p, piSlope θ₂ p)) :=
-- proof
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨main h_ne, rfl⟩

/--
[joint_preimage_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma joint_preimage_card_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ₁ θ₂ : F}
  {A₁ A₂ : Finset F}
-- given
  (h_ne : θ₁ ≠ θ₂) :
-- imply
  (Finset.univ.filter (fun p : F × F => piSlope θ₁ p ∈ A₁ ∧ piSlope θ₂ p ∈ A₂)).card =
    A₁.card * A₂.card := by
-- proof
  set g := fun p : F × F => (piSlope θ₁ p, piSlope θ₂ p)
  have hinj : Function.Injective g := main h_ne
  have hsurj : Function.Surjective g := (piSlope_pair_bijective_path h_ne).surjective
  have hpre : Finset.univ.filter (fun p : F × F => piSlope θ₁ p ∈ A₁ ∧ piSlope θ₂ p ∈ A₂) =
      (A₁ ×ˢ A₂).preimage g hinj.injOn := by
    ext p
    simp [Finset.mem_preimage, Finset.mem_product, g]
  rw [hpre, Finset.card_preimage]
  convert Finset.card_product A₁ A₂
  ext ⟨b₁, b₂⟩
  simp only [Finset.mem_filter, Finset.mem_product, Set.mem_range]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hsurj _⟩⟩

/--
[piSlope_fiber_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma piSlope_fiber_card_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ b : F} :
-- imply
  (Finset.univ.filter (fun p : F × F => piSlope θ p = b)).card = Fintype.card F := by
-- proof
  have hinj : Function.Injective (fun y : F => (b - θ * y, y)) := by
    intro a c h
    exact (Prod.mk.inj h).2
  have hset : Finset.univ.filter (fun p : F × F => piSlope θ p = b) =
      Finset.univ.image (fun y : F => (b - θ * y, y)) := by
    ext ⟨x, y⟩
    constructor
    ·
      intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp only [piSlope] at h
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      refine ⟨y, ?_, rfl⟩
      rw [← h]
      ring
    ·
      intro h
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h
      obtain ⟨y', hx, hy'⟩ := h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [piSlope]
      rw [← hx, ← hy']
      ring
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/--
[fourier_numerical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma fourier_numerical_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {X D S q : ℕ}
-- given
  (h_s_le : 2 * S ≤ q)
  (h_q : q > 0)
  (h_D : D > 0)
  (h_var : X * D * D * (q - S) * (q - S) ≤ S * D * q * q * q) :
-- imply
  D * X ≤ 4 * S * q := by
-- proof
  have hqS : q ≤ 2 * (q - S) := by
    have h := h_s_le
    omega
  have hq2 : q * q ≤ 4 * (q - S) * (q - S) := by nlinarith [Nat.mul_le_mul hqS hqS]
  have h1 : X * D * (q - S) * (q - S) ≤ S * q * q * q :=
    Nat.le_of_mul_le_mul_left (by nlinarith [h_var]) h_D
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos h_q h_q)
  calc
    _ ≤ D * X * (4 * (q - S) * (q - S)) := Nat.mul_le_mul_left _ hq2
    _ = 4 * (X * D * (q - S) * (q - S)) := by ring
    _ ≤ 4 * (S * q * q * q) := Nat.mul_le_mul_left 4 h1
    _ = 4 * S * q * (q * q) := by ring

/--
[FourierBound.preimage_card_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma preimage_card_eq_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ : F}
  {A : Finset F} :
-- imply
  (Finset.univ.filter (fun x : F × F => piSlope θ x ∈ A)).card = Fintype.card F * A.card := by
-- proof
  have hdisj : ∀ b₁ ∈ A, ∀ b₂ ∈ A, b₁ ≠ b₂ →
    Disjoint (Finset.univ.filter (fun x : F × F => piSlope θ x = b₁))
      (Finset.univ.filter (fun x : F × F => piSlope θ x = b₂)) :=
    fun _ _ _ _ hne => Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1 ▸ h2))
  have hsplit : Finset.univ.filter (fun x : F × F => piSlope θ x ∈ A) =
    A.biUnion (fun b => Finset.univ.filter (fun x : F × F => piSlope θ x = b)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨piSlope θ x, h, rfl⟩, fun ⟨b, hb, hxb⟩ => hxb ▸ hb⟩
  rw [hsplit, Finset.card_biUnion hdisj]
  simp only [piSlope_fiber_card_path, Finset.sum_const]
  ring

/--
[FourierBound.variance_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma variance_bound_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {X : Finset (F × F)}
  {D : Finset F}
  {M : ℕ}
-- given
  (h_X : X.Nonempty)
  (h_M_def : M = ∑ θ ∈ D, (X.image (piSlope θ)).card)
  (h_M_le_qD : M ≤ Fintype.card F * D.card) :
-- imply
  X.card * (Fintype.card F * D.card - M) * (Fintype.card F * D.card - M) ≤
    Fintype.card F * Fintype.card F * Fintype.card F * M := by
-- proof
  have hx := h_X
  have hM := h_M_le_qD
  set q := Fintype.card F
  set f : F × F → ℕ := fun x => (D.filter (fun θ => piSlope θ x ∈ X.image (piSlope θ))).card
  set c : F → ℕ := fun θ => (X.image (piSlope θ)).card
  have hMc : M = ∑ θ ∈ D, c θ := h_M_def
  have hfX : ∀ x ∈ X, f x = D.card := by
    intro x hx
    simp only [f]
    congr 1
    ext θ
    simp only [Finset.mem_filter]
    exact ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ hx⟩⟩
  have hSf : ∑ x : F × F, f x = q * M := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm, hMc, Finset.mul_sum]
    congr 1
    ext θ
    rw [show ∑ x : F × F, (if piSlope θ x ∈ X.image (piSlope θ) then (1:ℕ) else 0) =
      (Finset.univ.filter (fun x : F × F => piSlope θ x ∈ X.image (piSlope θ))).card from
        (Finset.card_filter _ _).symm]
    exact preimage_card_eq_path (θ := θ) (A := X.image (piSlope θ))
  have hSf2 : ∑ x : F × F, f x ^ 2 ≤ q * M + M * M := by
    have step : ∑ x : F × F, (f x)² =
      ∑ θ₁ ∈ D, ∑ θ₂ ∈ D, (Finset.univ.filter (fun x : F × F =>
        piSlope θ₁ x ∈ X.image (piSlope θ₁) ∧ piSlope θ₂ x ∈ X.image (piSlope θ₂))).card := by
      simp_rw [f, Finset.card_filter, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext θ₁
      rw [Finset.sum_comm]
      congr 1
      ext θ₂
      have h : ∀ x : F × F, (if piSlope θ₁ x ∈ X.image (piSlope θ₁) then (1:ℕ) else 0) * (if piSlope θ₂ x ∈ X.image (piSlope θ₂) then 1 else 0) = if (piSlope θ₁ x ∈ X.image (piSlope θ₁) ∧ piSlope θ₂ x ∈ X.image (piSlope θ₂)) then 1 else 0 := by
        intro x
        split_ifs <;> simp_all
      simp_rw [h]
    rw [step]
    calc
      _ ≤ ∑ θ₁ ∈ D, ∑ θ₂ ∈ D, (if θ₁ = θ₂ then q * c θ₁ else c θ₁ * c θ₂) := by
        apply Finset.sum_le_sum
        intro θ₁ _
        apply Finset.sum_le_sum
        intro θ₂ _
        split_ifs with heq
        ·
          subst heq
          have hsimp : (Finset.univ.filter (fun x : F × F =>
            piSlope θ₁ x ∈ X.image (piSlope θ₁) ∧ piSlope θ₁ x ∈ X.image (piSlope θ₁))) =
            Finset.univ.filter (fun x : F × F => piSlope θ₁ x ∈ X.image (piSlope θ₁)) := by
            ext x
            simp
          rw [hsimp, preimage_card_eq_path]
        ·
          exact le_of_eq (joint_preimage_card_path (A₁ := X.image (piSlope θ₁))
            (A₂ := X.image (piSlope θ₂)) heq)
      _ ≤ q * (∑ θ ∈ D, c θ) + (∑ θ ∈ D, c θ) * (∑ θ ∈ D, c θ) := by
        have h : ∀ θ₁ ∈ D, (∑ θ₂ ∈ D, if θ₁ = θ₂ then q * c θ₁ else c θ₁ * c θ₂) ≤
            q * c θ₁ + c θ₁ * (∑ θ ∈ D, c θ) := by
          intro θ₁ hθ₁
          rw [← D.add_sum_erase _ hθ₁]
          simp only [ite_true]
          apply Nat.add_le_add_left
          have h2 : ∀ θ₂ ∈ D.erase θ₁,
            (if θ₁ = θ₂ then q * c θ₁ else c θ₁ * c θ₂) = c θ₁ * c θ₂ :=
            fun θ₂ hθ₂ => ite_eq_right (Finset.ne_of_mem_erase hθ₂).symm
          rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
          exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
        refine le_trans (Finset.sum_le_sum h) (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = q * M + M * M := by rw [← hMc]
  suffices h : (X.card : ℤ) * ((q : ℤ) * D.card - M) * ((q : ℤ) * D.card - M) ≤
    (q : ℤ) * q * q * M by exact_mod_cast h
  have step1 : (X.card : ℤ) * ((q : ℤ) * D.card - M)² ≤
    ∑ x : F × F, ((q : ℤ) * (f x : ℤ) - M)² := by
    have heq : ∀ x ∈ X, ((q : ℤ) * (f x : ℤ) - M)² = ((q : ℤ) * D.card - M)² := by
      intro x hx
      have hfx : (f x : ℤ) = (D.card : ℤ) := by exact_mod_cast hfX x hx
      rw [hfx]
    calc
      _ = ∑ x ∈ X, ((q : ℤ) * D.card - M)² := by simp [Finset.sum_const]
      _ = ∑ x ∈ X, ((q : ℤ) * (f x : ℤ) - M)² := (Finset.sum_congr rfl heq).symm
      _ ≤ ∑ x : F × F, ((q : ℤ) * (f x : ℤ) - M)² :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  have step2 : ∑ x : F × F, ((q : ℤ) * (f x : ℤ) - M)² ≤ (q : ℤ) * q * q * M := by
    have expand : ∑ x : F × F, ((q : ℤ) * (f x : ℤ) - M)² =
      (q : ℤ)² * (∑ x : F × F, (f x : ℤ)²) - 2 * q * M * (∑ x : F × F, (f x : ℤ)) +
      (M : ℤ)² * Fintype.card (F × F) := by
      have h : ∀ x : F × F, ((q : ℤ) * (f x : ℤ) - M)² =
        (q : ℤ)² * (f x : ℤ)² - 2 * q * M * (f x : ℤ) + M² := by
        intro x
        ring
      simp_rw [h]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ]
      ring
    have hsum : (∑ x : F × F, (f x : ℤ)) = (q : ℤ) * M := by exact_mod_cast hSf
    have hcard : (Fintype.card (F × F) : ℤ) = (q : ℤ) * q := by
      exact_mod_cast Fintype.card_prod F F
    rw [expand, hsum, hcard]
    have hsq : (∑ x : F × F, (f x : ℤ)²) ≤ (q : ℤ) * M + M * M := by
      have hcast : (∑ x : F × F, (f x : ℤ)²) = ↑(∑ x : F × F, f x ^ 2) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hSf2
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (q : ℤ))]
  linarith [step1, step2, sq_abs ((q : ℤ) * ↑D.card - ↑M)]

/--
[fourier_bound_finite_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
@[path]
private lemma fourier_bound_finite_field_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {X : Finset (F × F)}
  {D : Finset F}
  {S : ℕ}
-- given
  (h_S : ∀ θ ∈ D, (X.image (piSlope θ)).card ≤ S)
  (h_S_le : 2 * S ≤ Fintype.card F)
  (h_X : X.Nonempty)
  (h_D : D.Nonempty) :
-- imply
  D.card * X.card ≤ 4 * S * Fintype.card F := by
-- proof
  set q := Fintype.card F with hq_def
  have hq_pos : q > 0 := Fintype.card_pos
  have hDc_pos : D.card > 0 := h_D.card_pos
  set M := ∑ θ ∈ D, (X.image (piSlope θ)).card
  have hM_le : M ≤ S * D.card := calc
    _ = ∑ θ ∈ D, (X.image (piSlope θ)).card := rfl
    _ ≤ ∑ _ ∈ D, S := Finset.sum_le_sum h_S
    _ = S * D.card := by simp [Finset.sum_const, mul_comm]
  have hSq : S ≤ q := by omega
  have hM_le_qD : M ≤ q * D.card := calc
    _ ≤ S * D.card := hM_le
    _ ≤ q * D.card := Nat.mul_le_mul_right _ hSq
  apply fourier_numerical_path (F := F) (X := X.card) (D := D.card) (S := S) (q := q) h_S_le hq_pos hDc_pos
  have hqD_ge : D.card * (q - S) ≤ q * D.card - M := by
    have h3 : D.card * (q - S) = q * D.card - S * D.card := by
      rw [(Nat.sub_mul q S D.card).symm]
      ring
    omega
  have hvar : X.card * (q * D.card - M) * (q * D.card - M) ≤ q * q * q * M :=
    variance_bound_path (X := X) (D := D) (M := M) h_X rfl hM_le_qD
  calc
    _ = X.card * (D.card * (q - S)) * (D.card * (q - S)) := by ring
    _ ≤ X.card * (q * D.card - M) * (q * D.card - M) := by
      nlinarith [Nat.mul_le_mul hqD_ge hqD_ge,
        Nat.mul_le_mul_left X.card (Nat.mul_le_mul hqD_ge hqD_ge)]
    _ ≤ q * q * q * M := hvar
    _ ≤ q * q * q * (S * D.card) := Nat.mul_le_mul_left _ hM_le
    _ = S * D.card * q * q * q := by ring


/--
[piSlope_pair_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.piSlope_pair_injective
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ₁ θ₂ : F}
-- given
  (hne : θ₁ ≠ θ₂) :
-- imply
  Function.Injective (fun p : F × F => (piSlope θ₁ p, piSlope θ₂ p)) :=
-- proof
  main hne

/--
[piSlope_pair_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.piSlope_pair_bijective
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ₁ θ₂ : F}
-- given
  (hne : θ₁ ≠ θ₂) :
-- imply
  Function.Bijective (fun p : F × F => (piSlope θ₁ p, piSlope θ₂ p)) :=
-- proof
  piSlope_pair_bijective_path hne

/--
[joint_preimage_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.joint_preimage_card
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ₁ θ₂ : F}
  {A₁ A₂ : Finset F}
-- given
  (hne : θ₁ ≠ θ₂) :
-- imply
  (Finset.univ.filter (fun p : F × F => piSlope θ₁ p ∈ A₁ ∧ piSlope θ₂ p ∈ A₂)).card =
    A₁.card * A₂.card :=
-- proof
  joint_preimage_card_path hne

/--
[piSlope_fiber_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.piSlope_fiber_card
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ : F}
  {b : F} :
-- imply
  (Finset.univ.filter (fun p : F × F => piSlope θ p = b)).card = Fintype.card F :=
-- proof
  piSlope_fiber_card_path

/--
[fourier_numerical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.fourier_numerical
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {Xc Dc S q : ℕ}
-- given
  (hS_le : 2 * S ≤ q)
  (hq_pos : 0 < q)
  (hDc_pos : 0 < Dc)
  (hvar : Xc * Dc * Dc * (q - S) * (q - S) ≤ S * Dc * q * q * q) :
-- imply
  Dc * Xc ≤ 4 * S * q :=
-- proof
  fourier_numerical_path (F := F) (X := Xc) (D := Dc) (S := S) (q := q) hS_le hq_pos hDc_pos hvar

/--
[FourierBound.preimage_card_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.preimage_card_eq
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {θ : F}
  {A : Finset F} :
-- imply
  (Finset.univ.filter (fun x : F × F => FourierBound.piSlope θ x ∈ A)).card =
    Fintype.card F * A.card :=
-- proof
  preimage_card_eq_path

/--
[FourierBound.variance_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.variance_bound
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {X : Finset (F × F)}
  {D : Finset F}
  {M : ℕ}
-- given
  (hX : X.Nonempty)
  (hM_def : M = ∑ θ ∈ D, (X.image (piSlope θ)).card)
  (hM_le_qD : M ≤ Fintype.card F * D.card) :
-- imply
  X.card * (Fintype.card F * D.card - M) * (Fintype.card F * D.card - M) ≤
    Fintype.card F * Fintype.card F * Fintype.card F * M :=
-- proof
  variance_bound_path hX hM_def hM_le_qD

/--
[fourier_bound_finite_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/FourierBoundFF.lean)
-/
public abbrev FourierBound.FourierBound.fourier_bound_finite_field
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {X : Finset (F × F)}
  {D : Finset F}
  {S : ℕ}
-- given
  (hS : ∀ θ ∈ D, (X.image (piSlope θ)).card ≤ S)
  (hS_le : 2 * S ≤ Fintype.card F)
  (hX : X.Nonempty)
  (hD : D.Nonempty) :
-- imply
  D.card * X.card ≤ 4 * S * Fintype.card F :=
-- proof
  fourier_bound_finite_field_path (X := X) (D := D) (S := S) hS hS_le hX hD


-- created on 2026-10-23
-- updated on 2026-12-19
