module
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part8
public import Def.Analysis.MeasureTheory.Section_1_4_3.Part4
public import Instance.Analysis.MeasureTheory.Section_1_4_3
public import Instance.Zero.CountablyAdditiveMeasure


public section

noncomputable instance CountablyAdditiveMeasure.instAdd {X:Type*} {B: ConcreteSigmaAlgebra X} : Add (CountablyAdditiveMeasure B) :=
  {
    add := fun μ ν =>
      {
        toFinitelyAdditiveMeasure := μ.toFinitelyAdditiveMeasure + ν.toFinitelyAdditiveMeasure
        measure_countable_additive := by
          intro E hE hdisj
          have hμnn : ∀ n, 0 ≤ μ.toFinitelyAdditiveMeasure.measure (E n) :=
            fun n => μ.toFinitelyAdditiveMeasure.measure_pos (E n) (hE n)
          have hνnn : ∀ n, 0 ≤ ν.toFinitelyAdditiveMeasure.measure (E n) :=
            fun n => ν.toFinitelyAdditiveMeasure.measure_pos (E n) (hE n)
          calc
            (μ.toFinitelyAdditiveMeasure + ν.toFinitelyAdditiveMeasure).measure (⋃ n, E n)
                = μ.toFinitelyAdditiveMeasure.measure (⋃ n, E n) +
                    ν.toFinitelyAdditiveMeasure.measure (⋃ n, E n) := rfl
            _ = (∑' n, ((μ.toFinitelyAdditiveMeasure.measure (E n)).toENNReal : EReal)) +
                  (∑' n, ((ν.toFinitelyAdditiveMeasure.measure (E n)).toENNReal : EReal)) := by
                  rw [μ.measure_countable_additive E hE hdisj,
                    ν.measure_countable_additive E hE hdisj]
                  simp_rw [EReal.coe_toENNReal (hμnn _), EReal.coe_toENNReal (hνnn _)]
            _ = ∑' n, (((μ.toFinitelyAdditiveMeasure.measure (E n)).toENNReal +
                         (ν.toFinitelyAdditiveMeasure.measure (E n)).toENNReal : ENNReal) : EReal) := by
                  exact EReal.tsum_add_coe_ennreal
            _ = ∑' n, (μ.toFinitelyAdditiveMeasure.measure (E n) +
                         ν.toFinitelyAdditiveMeasure.measure (E n)) := by
                  congr 1
                  funext n
                  rw [EReal.coe_ennreal_add, EReal.coe_toENNReal (hμnn n),
                    EReal.coe_toENNReal (hνnn n)]
      }
  }
