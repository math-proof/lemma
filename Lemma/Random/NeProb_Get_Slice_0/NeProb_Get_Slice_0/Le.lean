import Lemma.Random.NeProb_Circ.NeProb.Measurable
import Lemma.Random.SinglePSpacePiGet_Slice.AEMeasurableGet_Slice_Pi.Le
open MeasureTheory Random Fun


/--
A nonzero atom of a length-`n` random vector stays nonzero on a prefix:
`ℙ(x[:n] = «\sf{x}»[:n]) ≠ 0` and `t ≤ n` give
`ℙ(x[:t] = «\sf{x}»[:t]) ≠ 0`.

Python: Random.NeProb_Get_Slice_0.NeProb_Get_Slice_0.Le, for `index = slice(0, t)` on a random
vector of shape `(n,)`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [CountableMeasure α]
  [Countable α]
  [MeasurableSingletonClass α]
  {π : Measure Ω}
  {x : ℕ → Ω → α} {«\sf{x}» : ℕ → α} {n t : ℕ} [SinglePSpace π x[:n]]
-- given
  (ht : t ≤ n)
  (h : ℙ[π](x[:n] = «\sf{x}»[:n]) ≠ 0) :
-- imply
  have : SinglePSpace π x[:t] :=
    SinglePSpacePiGet_Slice.AEMeasurableGet_Slice_Pi.Le ht ‹SinglePSpace π x[:n]›.aemeasurable
  ℙ[π](x[:t] = «\sf{x}»[:t]) ≠ 0 := by
-- proof
  intro hxt
  let g (v : Fin n → α) : Fin t → α := v ∘ Fin.castLE ht
  have hg : Measurable g :=
    Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE ht i)
  let x₀ : Ω → Fin n → α := (‹SinglePSpace π x[:n]›.aemeasurable).mk x[:n]
  have hx₀ : Measurable x₀ := ‹SinglePSpace π x[:n]›.aemeasurable.measurable_mk
  have : SinglePSpace π x₀ :=
    SinglePSpacePi.Measurable hx₀
  have hgx : g ∘ x[:n] = x[:t] := by
    funext ω i
    rfl
  have hgv : g «\sf{x}»[:n] = «\sf{x}»[:t] := by
    funext i
    rfl
  have hmap : π.map x₀ = π.map x[:n] := by
    rw [← Measure.mapₗ_apply_of_measurable hx₀,
      Measure.mapₗ_mk_apply_of_aemeasurable ‹SinglePSpace π x[:n]›.aemeasurable]
  have h0 : π.prob x₀ «\sf{x}»[:n] ≠ 0 := by
    unfold Measure.prob at h ⊢
    rwa [← hmap] at h
  have : Fact (Measurable x₀) := ⟨hx₀⟩
  have hne :=
    NeProb_Circ.NeProb.Measurable (x := x₀) (g := g) («\sf{x}» := «\sf{x}»[:n]) hg ⟨hx₀⟩ (h := h0)
  have hmapt : π.map (g ∘ x₀) = π.map x[:t] := by
    rw [← hgx]
    apply Measure.map_congr
    apply (‹SinglePSpace π x[:n]›.aemeasurable.ae_eq_mk.fun_comp g).symm
  unfold Measure.prob
  rwa [← hgv, ← hmapt]


-- created on 2021-07-23
-- updated on 2026-12-12
