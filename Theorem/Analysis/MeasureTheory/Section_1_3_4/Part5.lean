module
public import Theorem.Analysis.MeasureTheory.Section_1_3_3.Part2
public import Instance.SeminormedAddCommGroup.PreL1
public import Instance.NormedSpace.Complex.PreL1


public section

theorem PreL1.dist_eq {d:ℕ} (F G: PreL1 d) : dist F G = ‖F-G‖ :=
  dist_eq_norm F G

