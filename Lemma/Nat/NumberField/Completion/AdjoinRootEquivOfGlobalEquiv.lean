module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.NumberTheory.NumberField.Completion.FiniteLiesOverInstances
public import Theorem.Nat.NumberField.Completion.AdjoinRootEquiv
open scoped NumberField NumberField.LiesOver


/--
[adicCompletion_algEquiv_adjoinRoot_of_globalEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Completion/AdjoinRootEquivOfGlobalEquiv.lean)
-/
@[path]
private lemma main
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
  {w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)} [w.asIdeal.LiesOver v.asIdeal]
  {g : Polynomial K}
-- given
  (hg : Irreducible (g.map (algebraMap K (v.adicCompletion K))))
  (e : L ≃ₐ[K] AdjoinRoot g) :
-- imply
  Nonempty (w.adicCompletion L ≃ₐ[v.adicCompletion K]
    AdjoinRoot (g.map (algebraMap K (v.adicCompletion K)))) := by
-- proof
  let q := g.map (algebraMap K (v.adicCompletion K))
  let x : L := e.symm (AdjoinRoot.root g)
  have hx : g.aeval x = 0 := calc
    _ = e.symm (g.aeval (AdjoinRoot.root g)) :=
      Polynomial.aeval_algHom_apply e.symm.toAlgHom (AdjoinRoot.root g) g
    _ = 0 := by simp
  have hx_completion :
    (q.aeval (algebraMap L (w.adicCompletion L) x)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval ((Algebra.algHom K L (w.adicCompletion L)) x) g = 0
    rw [Polynomial.aeval_algHom_apply, hx, map_zero]
  apply IsDedekindDomain.HeightOneSpectrum.adicCompletion_algEquiv_adjoinRoot_of_root
    (x := algebraMap L (w.adicCompletion L) x) hg
  · exact e.toLinearEquiv.finrank_eq.trans finrank_quotient_span_eq_natDegree
  · exact hx_completion


-- created on 2026-10-20
-- updated on 2026-12-05
