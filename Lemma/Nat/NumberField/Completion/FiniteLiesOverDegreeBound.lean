module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.NumberTheory.NumberField.Completion.FiniteLiesOverInstances
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
open scoped NumberField NumberField.LiesOver TensorProduct Valued
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
public section


/--
[finrank_adicCompletion_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Completion/FiniteLiesOverDegreeBound.lean)
-/
@[path]
private lemma main
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
-- given
  (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L))
  (h : Ideal.LiesOver w.asIdeal v.asIdeal) :
-- imply
  Module.finrank (v.adicCompletion K) (w.adicCompletion L) ≤
    Module.finrank K L := by
-- proof
  letI := h
  let Φ : v.adicCompletion K ⊗[K] L →ₗ[v.adicCompletion K]
    w.adicCompletion L :=
    (Algebra.TensorProduct.lift
      (Algebra.algHom (v.adicCompletion K) (v.adicCompletion K)
        (w.adicCompletion L))
      (Algebra.algHom K L (w.adicCompletion L))
      (fun _ _ => mul_comm ..)).toLinearMap
  have h_dense : DenseRange Φ := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  have h_surjective : Function.Surjective Φ := by
    have hclosure : closure (↑Φ.range) = Set.univ := by
      simpa only [← Φ.coe_range] using h_dense.closure_range
    rwa [← Set.range_eq_univ, ← Φ.coe_range,
      ← Φ.range.closed_of_finiteDimensional.closure_eq]
  calc
    _ ≤ Module.finrank (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) :=
      LinearMap.finrank_le_finrank_of_surjective h_surjective
    _ = Module.finrank K L := Module.finrank_baseChange


lemma IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_le
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
-- given
  (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L))
  (h : Ideal.LiesOver w.asIdeal v.asIdeal) :
-- imply
  Module.finrank (v.adicCompletion K) (w.adicCompletion L) ≤
    Module.finrank K L :=
-- proof
  main v w h


-- created on 2026-10-20
-- updated on 2026-10-26
