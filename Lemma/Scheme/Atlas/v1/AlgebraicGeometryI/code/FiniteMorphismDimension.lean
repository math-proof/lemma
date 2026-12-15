module
public import Initialize.Tactic.Attr.Basic
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Order PrimeSpectrum


public abbrev FiniteMorphismDimension.PrimeSpectrum.comap_strictMono_of_isIntegral
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A] :
-- imply
  StrictMono (PrimeSpectrum.comap (algebraMap B A)) := by
-- proof
  intro p q hpq
  have hpq' : p.asIdeal < q.asIdeal := hpq
  obtain ⟨hle, x, hxq, hxp⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hpq'
  exact Ideal.under_lt_under_of_integral_mem_sdiff hle ⟨hxq, hxp⟩
    (Algebra.IsIntegral.isIntegral x)

public abbrev FiniteMorphismDimension.ringKrullDim_le_of_integral
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A] :
-- imply
  ringKrullDim A ≤ ringKrullDim B :=
-- proof
  krullDim_le_of_strictMono _ PrimeSpectrum.comap_strictMono_of_isIntegral

public abbrev FiniteMorphismDimension.exists_lift_chain
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A]
  {n : ℕ}
  {f : Fin (n + 1) → PrimeSpectrum B}
-- given
  (hinj : Function.Injective (algebraMap B A))
  (hf : ∀ i : Fin n, f i.castSucc < f i.succ) :
-- imply
  ∃ g : Fin (n + 1) → PrimeSpectrum A, (∀ i, PrimeSpectrum.comap (algebraMap B A) (g i) = f i) ∧ (∀ i : Fin n, g i.castSucc < g i.succ) := by
-- proof
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap B A)) :=
    RingHom.IsIntegral.comap_surjective (Algebra.isIntegral_def.mp inferInstance) hinj
  induction n with
  | zero =>
    obtain ⟨q, hq⟩ := hsurj (f 0)
    exact ⟨fun _ => q, fun i => by fin_cases i; exact hq, fun i => by fin_cases i⟩
  | succ n ih =>
    have hf' : ∀ i : Fin n, (f ∘ Fin.castSucc) i.castSucc < (f ∘ Fin.castSucc) i.succ :=
      fun i => hf i.castSucc
    obtain ⟨g', hg'_comap, hg'_strict⟩ := ih (f := f ∘ Fin.castSucc) hf'
    have hle : (g' (Fin.last n)).asIdeal.comap (algebraMap B A) ≤
      (f (Fin.last (n + 1))).asIdeal := by
      have h := congr_arg PrimeSpectrum.asIdeal (hg'_comap (Fin.last n))
      simp only [Function.comp, PrimeSpectrum.comap_asIdeal] at h
      rw [h]; exact le_of_lt (hf (Fin.last n))
    obtain ⟨Q, hQ_ge, hQ_prime, hQ_comap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral
        (f (Fin.last (n + 1))).asIdeal (g' (Fin.last n)).asIdeal hle
    let qLast : PrimeSpectrum A := ⟨Q, hQ_prime⟩
    refine ⟨Fin.snoc g' qLast, ?_, ?_⟩
    ·
      intro i
      refine Fin.lastCases ?_ ?_ i
      ·
        simp only [Fin.snoc_last]
        exact PrimeSpectrum.ext hQ_comap
      ·
        intro j
        simp only [Fin.snoc_castSucc]
        exact hg'_comap j
    ·
      intro i
      refine Fin.lastCases ?_ ?_ i
      ·
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
        refine lt_of_le_of_ne hQ_ge ?_
        intro heq
        have h1 : PrimeSpectrum.comap (algebraMap B A) qLast = f (Fin.last (n + 1)) :=
          PrimeSpectrum.ext hQ_comap
        have h2 := hg'_comap (Fin.last n)
        simp only [Function.comp] at h2
        exact absurd (by rw [← h2, heq, h1, Fin.succ_last])
          (ne_of_lt (hf (Fin.last n)))
      ·
        intro j; simp only [Fin.snoc_castSucc, Fin.succ_castSucc]; exact hg'_strict j

public abbrev FiniteMorphismDimension.ringKrullDim_ge_of_injective_integral
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A]
-- given
  (hinj : Function.Injective (algebraMap B A)) :
-- imply
  ringKrullDim B ≤ ringKrullDim A := by
-- proof
  unfold ringKrullDim
  apply iSup_le
  intro chain_B
  obtain ⟨g, _, hg_strict⟩ := exists_lift_chain hinj (f := chain_B.toFun) chain_B.step
  exact le_iSup_of_le ⟨chain_B.length, g, hg_strict⟩ le_rfl

public abbrev FiniteMorphismDimension.ringKrullDim_eq_of_injective_finite
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A]
-- given
  (hinj : Function.Injective (algebraMap B A)) :
-- imply
  ringKrullDim A = ringKrullDim B := by
-- proof
  have hintegral : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  exact le_antisymm
    (@ringKrullDim_le_of_integral B A _ _ _ hintegral)
    (@ringKrullDim_ge_of_injective_integral B A _ _ _ hintegral hinj)

/--
[PrimeSpectrum.comap_strictMono_of_isIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/FiniteMorphismDimension.lean)
-/
@[path]
private lemma main
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A] :
-- imply
  StrictMono (PrimeSpectrum.comap (algebraMap B A)) :=
-- proof
  _root_.FiniteMorphismDimension.PrimeSpectrum.comap_strictMono_of_isIntegral

/--
[ringKrullDim_le_of_integral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/FiniteMorphismDimension.lean)
-/
@[path]
private lemma ringKrullDim_le_of_integral_path
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A] :
-- imply
  ringKrullDim A ≤ ringKrullDim B :=
-- proof
  _root_.FiniteMorphismDimension.ringKrullDim_le_of_integral

/--
[exists_lift_chain](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/FiniteMorphismDimension.lean)
-/
@[path]
private lemma exists_lift_chain_path
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A]
  {n : ℕ}
  {f : Fin (n + 1) → PrimeSpectrum B}
-- given
  (h : Function.Injective (algebraMap B A))
  (h₀ : ∀ i : Fin n, f[i.castSucc] < f[i.succ]) :
-- imply
  ∃ g : Fin (n + 1) → PrimeSpectrum A, (∀ i, PrimeSpectrum.comap (algebraMap B A) (g i) = f[i]) ∧ (∀ i : Fin n, g i.castSucc < g i.succ) :=
-- proof
  _root_.FiniteMorphismDimension.exists_lift_chain h h₀

/--
[ringKrullDim_ge_of_injective_integral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/FiniteMorphismDimension.lean)
-/
@[path]
private lemma ringKrullDim_ge_of_injective_integral_path
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Algebra.IsIntegral B A]
-- given
  (h : Function.Injective (algebraMap B A)) :
-- imply
  ringKrullDim B ≤ ringKrullDim A :=
-- proof
  _root_.FiniteMorphismDimension.ringKrullDim_ge_of_injective_integral h

/--
[ringKrullDim_eq_of_injective_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/FiniteMorphismDimension.lean)
-/
@[path]
private lemma ringKrullDim_eq_of_injective_finite_path
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A]
-- given
  (h : Function.Injective (algebraMap B A)) :
-- imply
  ringKrullDim A = ringKrullDim B :=
-- proof
  _root_.FiniteMorphismDimension.ringKrullDim_eq_of_injective_finite h


-- created on 2026-10-23
-- updated on 2026-12-15
