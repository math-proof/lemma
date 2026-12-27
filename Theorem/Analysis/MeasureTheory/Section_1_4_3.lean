module
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part8
public import Class.Analysis.MeasureTheory.Section_1_4_3


public section

/-- Two finitely additive measures on the same algebra are equal as soon as they assign the same
value to every set; the other fields are propositions, so proof irrelevance disposes of them.
Tagged so that the `ext` tactic applies to these measures. -/
@[ext] theorem FinitelyAdditiveMeasure.ext {X:Type*} {B: ConcreteBooleanAlgebra X}
    {μ ν : FinitelyAdditiveMeasure B} (h : ∀ A, μ.measure A = ν.measure A) : μ = ν := by
  cases μ with | mk m hpos hempty hadd =>
  cases ν with | mk m' hpos' hempty' hadd' =>
  have hm : m = m' := funext h
  subst hm
  rfl

theorem ConcreteBooleanAlgebra.restrict_iff {X : Type*} {B : ConcreteBooleanAlgebra X}
    {A : Set X} (h : B.measurable A) (E : Set A) :
    (B.restrict A).measurable E ↔ B.measurable (Subtype.val '' E) := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [Set.image_preimage_eq_inter_range, Subtype.range_val, Set.inter_eq_compl_compl_union_compl]
    exact B.compl_mem _ (B.union_mem _ _ (B.compl_mem _ hF) (B.compl_mem _ h))
  · intro hE
    exact ⟨_, hE, (Set.preimage_image_eq _ Subtype.val_injective).symm⟩
