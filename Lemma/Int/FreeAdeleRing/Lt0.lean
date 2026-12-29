import Mathlib
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
open NumberField Matrix Filter IsDedekindDomain Int
open scoped RestrictedProduct


private abbrev SplitsIdem
  (R : Type*)
  [CommRing R] :
  Prop :=
  ∀ N m n : ℕ,
    n > 0 →
      ∀ ε : R ^ (N × N),
        ∀ A' : Matrix (Fin (m * n)) (Fin N × Fin n) R,
        ∀ B' : Matrix (Fin N × Fin n) (Fin (m * n)) R,
        ε * ε = ε →
          A' * B' = 1 →
            B' * A' = Matrix.blockDiagonal (fun _ : Fin n => ε) →
              ∃ A : R ^ (m × N), ∃ B : R ^ (N × m),
                A * B = 1 ∧ B * A = ε

private lemma exists_splitting_of_isLocalRing
  [CommRing R]
  [IsLocalRing R]
  {N : ℕ}
  {ε : R ^ (N × N)}
-- given
  (h : ε * ε = ε) :
-- imply
  ∃ r : ℕ, ∃ A : R ^ (r × N), ∃ B : R ^ (N × r),
    A * B = 1 ∧ B * A = ε := by
-- proof
  classical
  set e : (Fin N → R) →ₗ[R] (Fin N → R) := ε.toLin' with he_def
  have he : e.comp e = e := by rw [he_def, ← Matrix.toLin'_mul, h]
  set M : Submodule R (Fin N → R) := LinearMap.range e with hM_def
  let p : (Fin N → R) →ₗ[R] M := e.rangeRestrict
  let s : M →ₗ[R] (Fin N → R) := M.subtype
  have hsp : s.comp p = e := by
    ext x i
    simp [s, p]
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
    apply Subtype.ext
    change e (e y) = e y
    exact congrArg (fun f : (Fin N → R) →ₗ[R] (Fin N → R) => f y) he
  have : Module.Finite R M := inferInstance
  have : Module.Projective R M := Module.Projective.of_split s p hps
  have : Module.Free R M := Module.free_of_flat_of_isLocalRing
  set r := Module.finrank R M
  let b : Module.Basis (Fin r) R M := Module.finBasis R M
  refine ⟨r, LinearMap.toMatrix' (b.equivFun.toLinearMap.comp p),
    LinearMap.toMatrix' (s.comp b.equivFun.symm.toLinearMap), ?_, ?_⟩
  ·
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ s p, hps, LinearMap.id_comp]
    ext x i
    simp
  ·
    rw [← LinearMap.toMatrix'_comp]
    have hε' : LinearMap.toMatrix' e = ε := by rw [he_def, LinearMap.toMatrix'_toLin']
    rw [← hε']
    congr 1
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc p _ _]
    have : b.equivFun.symm.toLinearMap.comp b.equivFun.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [this, LinearMap.id_comp, hsp]

private lemma trace_eq_of_splitting
  [CommRing R]
  [Fintype ι]
  [DecidableEq ι]
  {r : ℕ}
  {ε : Matrix ι ι R} {A : Matrix (Fin r) ι R} {B : Matrix ι (Fin r) R}
-- given
  (h₀ : A * B = 1)
  (h₁ : B * A = ε) :
-- imply
  ε.trace = r := by
-- proof
  rw [← h₁, Matrix.trace_mul_comm, h₀, Matrix.trace_one, Fintype.card_fin]

private lemma splitsIdem_of_isLocalRing
  [CommRing R] [IsLocalRing R] [CharZero R] :
-- imply
  SplitsIdem R := by
-- proof
  intro N m n hn ε A' B' hε hA'B' hB'A'
  classical
  obtain ⟨r, A, B, hAB, hBA⟩ := exists_splitting_of_isLocalRing (ε := ε) hε
  have h1 : ε.trace = r := trace_eq_of_splitting hAB hBA
  have h2 : (Matrix.blockDiagonal (fun _ : Fin n => ε)).trace = (m * n : ℕ) := by
    rw [← hB'A', Matrix.trace_mul_comm, hA'B', Matrix.trace_one, Fintype.card_fin]
  rw [Matrix.trace_blockDiagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h1,
    nsmul_eq_mul] at h2
  have h3 : n * r = m * n := by exact_mod_cast h2
  have hr : r = m := by
    rw [mul_comm] at h3
    exact Nat.eq_of_mul_eq_mul_right hn h3
  subst hr
  exact ⟨A, B, hAB, hBA⟩

private lemma hyps_map
  [CommRing R]
  [CommRing S]
  {N m n : ℕ} {ε : R ^ (N × N)}
  {A' : Matrix (Fin (m * n)) (Fin N × Fin n) R} {B' : Matrix (Fin N × Fin n) (Fin (m * n)) R}
-- given
  (φ : R →+* S)
  (h₀ : ε * ε = ε) (h₁ : A' * B' = 1)
  (h₂ : B' * A' = Matrix.blockDiagonal (fun _ : Fin n => ε)) :
-- imply
  ε.map φ * ε.map φ = ε.map φ ∧ A'.map φ * B'.map φ = 1 ∧
    B'.map φ * A'.map φ = Matrix.blockDiagonal (fun _ : Fin n => ε.map φ) := by
-- proof
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h₀]
  · rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, h₂, Matrix.blockDiagonal_map _ _ (map_zero φ)]

private lemma matrix_eq_of_map_eval_eq
  {R : ι → Type*} [∀ i, CommRing (R i)]
  {M M' : Matrix α β (∀ i, R i)}
-- given
  (h : ∀ i, M.map (Pi.evalRingHom R i) = M'.map (Pi.evalRingHom R i)) :
-- imply
  M = M' :=
-- proof
  Matrix.ext fun a b => funext fun i => congrFun (congrFun (h i) a) b

private lemma splitsIdem_pi
  {R : ι → Type*} [∀ i, CommRing (R i)]
-- given
  (h : ∀ i, SplitsIdem (R i)) :
-- imply
  SplitsIdem (∀ i, R i) := by
-- proof
  intro N m n hn ε A' B' hε hA'B' hB'A'
  have H : ∀ i, ∃ A : R i ^ (m × N), ∃ B : R i ^ (N × m),
      A * B = 1 ∧ B * A = ε.map (Pi.evalRingHom R i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hyps_map (Pi.evalRingHom R i) hε hA'B' hB'A'
    exact h i N m n hn _ _ _ h1 h2 h3
  choose A B hAB hBA using H
  have hA : ∀ i, Matrix.map (Matrix.of fun a b i => (A i)[a][b]) (Pi.evalRingHom R i) = A i :=
    fun i => by ext a b; rfl
  have hB : ∀ i, Matrix.map (Matrix.of fun a b i => (B i)[a][b]) (Pi.evalRingHom R i) = B i :=
    fun i => by ext a b; rfl
  refine ⟨Matrix.of fun a b i => (A i)[a][b], Matrix.of fun a b i => (B i)[a][b], ?_, ?_⟩
  · refine matrix_eq_of_map_eval_eq fun i => ?_
    rw [Matrix.map_mul, hA, hB, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  · refine matrix_eq_of_map_eval_eq fun i => ?_
    rw [Matrix.map_mul, hA, hB, hBA]

private lemma matrix_eq_of_map_fst_snd_eq
  [CommRing R] [CommRing S]
  {M M' : Matrix α β (R × S)}
-- given
  (h₀ : M.map (RingHom.fst R S) = M'.map (RingHom.fst R S))
  (h₁ : M.map (RingHom.snd R S) = M'.map (RingHom.snd R S)) :
-- imply
  M = M' :=
-- proof
  Matrix.ext fun a b => Prod.ext (congrFun (congrFun h₀ a) b) (congrFun (congrFun h₁ a) b)

private lemma splitsIdem_prod
  [CommRing R] [CommRing S]
-- given
  (h₀ : SplitsIdem R) (h₁ : SplitsIdem S) :
-- imply
  SplitsIdem (R × S) := by
-- proof
  intro N m n hn ε A' B' hε hA'B' hB'A'
  obtain ⟨h1, h2, h3⟩ := hyps_map (RingHom.fst R S) hε hA'B' hB'A'
  obtain ⟨A₁, B₁, hAB₁, hBA₁⟩ := h₀ N m n hn _ _ _ h1 h2 h3
  obtain ⟨k1, k2, k3⟩ := hyps_map (RingHom.snd R S) hε hA'B' hB'A'
  obtain ⟨A₂, B₂, hAB₂, hBA₂⟩ := h₁ N m n hn _ _ _ k1 k2 k3
  have hA1 : Matrix.map (Matrix.of fun a b => (A₁ a b, A₂ a b)) (RingHom.fst R S) = A₁ := by
    ext a b; rfl
  have hA2 : Matrix.map (Matrix.of fun a b => (A₁ a b, A₂ a b)) (RingHom.snd R S) = A₂ := by
    ext a b; rfl
  have hB1 : Matrix.map (Matrix.of fun a b => (B₁ a b, B₂ a b)) (RingHom.fst R S) = B₁ := by
    ext a b; rfl
  have hB2 : Matrix.map (Matrix.of fun a b => (B₁ a b, B₂ a b)) (RingHom.snd R S) = B₂ := by
    ext a b; rfl
  refine ⟨Matrix.of fun a b => (A₁ a b, A₂ a b), Matrix.of fun a b => (B₁ a b, B₂ a b), ?_, ?_⟩
  ·
    refine matrix_eq_of_map_fst_snd_eq ?_ ?_
    · rw [Matrix.map_mul, hA1, hB1, hAB₁, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [Matrix.map_mul, hA2, hB2, hAB₂, Matrix.map_one _ (map_zero _) (map_one _)]
  ·
    refine matrix_eq_of_map_fst_snd_eq ?_ ?_
    · rw [Matrix.map_mul, hA1, hB1, hBA₁]
    · rw [Matrix.map_mul, hA2, hB2, hBA₂]

private lemma exists_map_subtype_eq
  {R S : ι → Type*} [∀ i, CommRing (R i)] [∀ i, SetLike (S i) (R i)] [∀ i, SubringClass (S i) (R i)]
  {B : ∀ i, S i}
  {i : ι} {M : Matrix α β (R i)}
-- given
  (h : ∀ a b, M a b ∈ B i) :
-- imply
  ∃ M₀ : Matrix α β (B i), M₀.map (SubringClass.subtype (B i)) = M :=
-- proof
  ⟨Matrix.of fun a b => ⟨M a b, h a b⟩, by ext a b; rfl⟩

private lemma matrix_eq_of_map_evalRingHom_eq
  {R S : ι → Type*} [∀ i, CommRing (R i)] [∀ i, SetLike (S i) (R i)] [∀ i, SubringClass (S i) (R i)]
  {B : ∀ i, S i}
  {M M' : Matrix α β (Πʳ i, [R i, B i])}
-- given
  (h : ∀ i, M.map (RestrictedProduct.evalRingHom R i) =
    M'.map (RestrictedProduct.evalRingHom R i)) :
-- imply
  M = M' :=
-- proof
  Matrix.ext fun a b => RestrictedProduct.ext _ _ fun i => congrFun (congrFun (h i) a) b

private lemma splitsIdem_restrictedProduct
  {R S : ι → Type*} [∀ i, CommRing (R i)] [∀ i, SetLike (S i) (R i)] [∀ i, SubringClass (S i) (R i)]
  {B : ∀ i, S i}
-- given
  (h₀ : ∀ i, SplitsIdem (R i))
  (h₁ : ∀ i, SplitsIdem (B i)) :
-- imply
  SplitsIdem (Πʳ i, [R i, B i]) := by
-- proof
  intro N m n hn ε A' B' hε hA'B' hB'A'
  classical
  let good (i : ι) : Prop :=
    (∀ a b, ε a b i ∈ B i) ∧ (∀ a b, A' a b i ∈ B i) ∧ (∀ a b, B' a b i ∈ B i)
  have hgood : ∀ᶠ i in cofinite, good i := by
    exact Filter.Eventually.and
      (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (ε a b).2)
      (Filter.Eventually.and
        (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (A' a b).2)
        (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (B' a b).2))
  let φ : ∀ i, (Πʳ i, [R i, B i]) →+* R i := fun i => RestrictedProduct.evalRingHom R i
  have H : ∀ i, ∃ A : R i ^ (m × N), ∃ Bm : R i ^ (N × m),
      A * Bm = 1 ∧ Bm * A = ε.map (φ i) ∧
        (good i → (∀ a : Fin m, ∀ b : Fin N, A[a][b] ∈ B i) ∧
          (∀ a : Fin N, ∀ b : Fin m, Bm[a][b] ∈ B i)) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hyps_map (φ i) hε hA'B' hB'A'
    if hg : good i then
      obtain ⟨hgε, hgA, hgB⟩ := hg
      obtain ⟨ε₀, hε₀⟩ :=
        exists_map_subtype_eq (B := B) (i := i) (M := ε.map (φ i)) (fun a b => hgε a b)
      obtain ⟨A₀, hA₀⟩ :=
        exists_map_subtype_eq (B := B) (i := i) (M := A'.map (φ i)) (fun a b => hgA a b)
      obtain ⟨B₀, hB₀⟩ :=
        exists_map_subtype_eq (B := B) (i := i) (M := B'.map (φ i)) (fun a b => hgB a b)
      have hinj : Function.Injective
        (fun M : B i ^ (N × N) => M.map (SubringClass.subtype (B i))) :=
        fun _ _ h => Matrix.map_injective Subtype.val_injective h
      have hinj₁ : Function.Injective
        (fun M : B i ^ ((m * n) × (m * n)) =>
          M.map (SubringClass.subtype (B i))) :=
        fun _ _ h => Matrix.map_injective Subtype.val_injective h
      have hinj₂ : Function.Injective
        (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) (B i) =>
          M.map (SubringClass.subtype (B i))) :=
        fun _ _ h => Matrix.map_injective Subtype.val_injective h
      have e1 : ε₀ * ε₀ = ε₀ := hinj (by simp only [Matrix.map_mul, hε₀, h1])
      have e2 : A₀ * B₀ = 1 := hinj₁ (by simp only [Matrix.map_mul, hA₀, hB₀, h2]; rw [Matrix.map_one _ (map_zero _) (map_one _)])
      have e3 : B₀ * A₀ = Matrix.blockDiagonal (fun _ : Fin n => ε₀) := hinj₂ (by simp only [Matrix.map_mul, hA₀, hB₀, h3]; rw [Matrix.blockDiagonal_map _ _ (map_zero _), hε₀])
      obtain ⟨A, Bm, hAB, hBA⟩ := h₁ i N m n hn ε₀ A₀ B₀ e1 e2 e3
      refine ⟨A.map (SubringClass.subtype (B i)), Bm.map (SubringClass.subtype (B i)), ?_, ?_,
        fun _ => ⟨fun a b => (A a b).2, fun a b => (Bm a b).2⟩⟩
      · rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
      · rw [← Matrix.map_mul, hBA, hε₀]
    else
      obtain ⟨A, Bm, hAB, hBA⟩ := h₀ i N m n hn _ _ _ h1 h2 h3
      exact ⟨A, Bm, hAB, hBA, fun hg' => absurd hg' hg⟩
  choose A Bm hAB hBA hint using H
  let Ag : (Πʳ i, [R i, B i]) ^ (m × N) := Matrix.of fun a b =>
    RestrictedProduct.mk (fun i => A i a b) (hgood.mono fun i hi => (hint i hi).1 a b)
  let Bg : (Πʳ i, [R i, B i]) ^ (N × m) := Matrix.of fun a b =>
    RestrictedProduct.mk (fun i => Bm i a b) (hgood.mono fun i hi => (hint i hi).2 a b)
  have hA : ∀ i, Ag.map (φ i) = A i := fun i => by ext a b; rfl
  have hBg : ∀ i, Bg.map (φ i) = Bm i := fun i => by ext a b; rfl
  refine ⟨Ag, Bg, ?_, ?_⟩
  ·
    refine matrix_eq_of_map_evalRingHom_eq fun i => ?_
    change (Ag * Bg).map (φ i) = (1 : _ ^ (m × m)).map (φ i)
    rw [Matrix.map_mul, hA, hBg, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  ·
    refine matrix_eq_of_map_evalRingHom_eq fun i => ?_
    change (Bg * Ag).map (φ i) = ε.map (φ i)
    rw [Matrix.map_mul, hA, hBg, hBA]

private lemma free_of_splitsIdem
  [CommRing R]
  [AddCommGroup P]
  [Module R P]
  {m n : ℕ}
-- given
  (h₀ : SplitsIdem R)
  (h₁ : n > 0)
  (f : (Fin n → P) ≃ₗ[R] (Fin (m * n) → R)) :
-- imply
  Module.Free R P := by
-- proof
  classical
  let i0 : Fin n := ⟨0, h₁⟩
  let ι : P →ₗ[R] (Fin n → P) := LinearMap.single R (fun _ : Fin n => P) i0
  let π : (Fin n → P) →ₗ[R] P := LinearMap.proj i0
  let s : P →ₗ[R] (Fin (m * n) → R) := f.toLinearMap.comp ι
  let p : (Fin (m * n) → R) →ₗ[R] P := π.comp f.symm.toLinearMap
  have hps : ∀ x, p (s x) = x := fun x => by simp [p, s, π, ι, i0]
  let e : (Fin (m * n) → R) →ₗ[R] (Fin (m * n) → R) := s.comp p
  have he : ∀ y, e y = s (p y) := fun y => rfl
  let ε : R ^ ((m * n) × (m * n)) := LinearMap.toMatrix' e
  have hεe : ε.toLin' = e := Matrix.toLin'_toMatrix' e
  have hε : ε * ε = ε := by
    change LinearMap.toMatrix' e * LinearMap.toMatrix' e = LinearMap.toMatrix' e
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    exact LinearMap.ext fun y => by simp only [LinearMap.comp_apply, he, hps]
  let Ψ : (Fin n → P) →ₗ[R] (Fin (m * n) × Fin n → R) :=
    LinearMap.pi fun ki => (LinearMap.proj ki.1).comp (s.comp (LinearMap.proj ki.2))
  let Φ : (Fin (m * n) × Fin n → R) →ₗ[R] (Fin n → P) :=
    LinearMap.pi fun i => p.comp (LinearMap.pi fun k => LinearMap.proj (k, i))
  have hΨ : ∀ x ki, Ψ x ki = s (x ki.2) ki.1 := fun x ki => rfl
  have hΦ : ∀ y i, Φ y i = p (fun k => y (k, i)) := fun y i => rfl
  have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x => by
    funext i
    rw [hΦ]
    exact hps (x i)
  let A' : Matrix (Fin (m * n)) (Fin (m * n) × Fin n) R :=
    LinearMap.toMatrix' (f.toLinearMap.comp Φ)
  let B' : Matrix (Fin (m * n) × Fin n) (Fin (m * n)) R :=
    LinearMap.toMatrix' (Ψ.comp f.symm.toLinearMap)
  have hA'B' : A' * B' = 1 := by
    change LinearMap.toMatrix' _ * LinearMap.toMatrix' _ = 1
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, hΦΨ,
      LinearEquiv.apply_symm_apply]
  have hB'A' : B' * A' = Matrix.blockDiagonal (fun _ : Fin n => ε) := by
    change LinearMap.toMatrix' _ * LinearMap.toMatrix' _ = _
    rw [← LinearMap.toMatrix'_comp]
    ext ⟨k, i⟩ ⟨k', i'⟩
    rw [LinearMap.toMatrix'_apply, Matrix.blockDiagonal_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hΨ, hΦ]
    if hii : i = i' then
      subst hii
      rw [ite_eq_left rfl]
      change _ = LinearMap.toMatrix' e k k'
      rw [LinearMap.toMatrix'_apply, he]
      have h1 : (fun k'' : Fin (m * n) => (Pi.single (k', i) (1 : R) :
          Fin (m * n) × Fin n → R) (k'', i)) = Pi.single k' 1 := by
        funext k''
        simp [Pi.single_apply]
      rw [h1]
    else
      rw [ite_eq_right hii]
      have h0 : (fun k'' : Fin (m * n) => (Pi.single (k', i') (1 : R) :
          Fin (m * n) × Fin n → R) (k'', i)) = 0 := by
        funext k''
        simp [hii]
      rw [h0, map_zero, map_zero, Pi.zero_apply]
  obtain ⟨A, B, hAB, hBA⟩ := h₀ (m * n) m n h₁ ε A' B' hε hA'B' hB'A'
  have hAεB : A * ε * B = 1 := by
    rw [← hBA, ← Matrix.mul_assoc, hAB, Matrix.one_mul, hAB]
  let u : P →ₗ[R] (Fin m → R) := (Matrix.toLin' A).comp s
  let w : (Fin m → R) →ₗ[R] P := p.comp (Matrix.toLin' B)
  have hwu : w.comp u = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [u, w, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← Matrix.toLin'_mul_apply, hBA, hεe, he, hps, hps]
  have huw : u.comp w = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    simp only [u, w, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← he, ← hεe, ← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, hAεB,
      Matrix.toLin'_one, LinearMap.id_apply]
  refine Module.Free.of_equiv (LinearEquiv.ofLinearMap u w huw hwu).symm

private lemma charZero_completion
  [Field F] [NumberField F]
-- given
  (v : InfinitePlace F) :
-- imply
  CharZero v.Completion :=
-- proof
  charZero_of_injective_algebraMap (algebraMap F v.Completion).injective

private lemma charZero_adicCompletion
  [Field F] [NumberField F]
-- given
  (v : HeightOneSpectrum (𝓞 F)) :
-- imply
  CharZero (v.adicCompletion F) :=
-- proof
  charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective

private lemma charZero_adicCompletionIntegers
  [Field F] [NumberField F]
-- given
  (v : HeightOneSpectrum (𝓞 F)) :
-- imply
  CharZero (v.adicCompletionIntegers F) :=
-- proof
  have := charZero_adicCompletion v
  (v.adicCompletionIntegers F).subtype.charZero

private lemma splitsIdem_infiniteAdeleRing
  [Field F] [NumberField F] :
-- imply
  SplitsIdem (InfiniteAdeleRing F) :=
-- proof
  splitsIdem_pi (R := fun v : InfinitePlace F => v.Completion) fun v =>
    have := charZero_completion v
    splitsIdem_of_isLocalRing

private lemma splitsIdem_finiteAdeleRing
  [Field F] [NumberField F] :
-- imply
  SplitsIdem (FiniteAdeleRing (𝓞 F) F) :=
-- proof
  splitsIdem_restrictedProduct (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (B := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F)
    (fun v =>
      have := charZero_adicCompletion v
      splitsIdem_of_isLocalRing)
    (fun v =>
      have := charZero_adicCompletionIntegers v
      splitsIdem_of_isLocalRing)

private lemma splitsIdem_adeleRing
  [Field F] [NumberField F] :
-- imply
  SplitsIdem (AdeleRing (𝓞 F) F) :=
-- proof
  splitsIdem_prod (splitsIdem_infiniteAdeleRing (F := F)) (splitsIdem_finiteAdeleRing (F := F))

/--
[NumberField_AdeleRing_free_of_pi_linearEquiv_pi](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_NumberField_AdeleRing_free_of_pi_linearEquiv_pi.lean)
-/
@[path]
private lemma main
  [Field F] [NumberField F] [AddCommGroup P] [Module (AdeleRing (𝓞 F) F) P]
  {m n : ℕ}
-- given
  (h : n > 0)
  (f : (Fin n → P) ≃ₗ[AdeleRing (𝓞 F) F] (Fin (m * n) → AdeleRing (𝓞 F) F)) :
-- imply
  Module.Free (AdeleRing (𝓞 F) F) P :=
-- proof
  free_of_splitsIdem (splitsIdem_adeleRing (F := F)) h f


-- created on 2026-10-24
-- updated on 2026-12-20
