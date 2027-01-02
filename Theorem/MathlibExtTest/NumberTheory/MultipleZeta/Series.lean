module
public import Mathlib.Tactic.FinCases
public import Def.NumberTheory.MultipleZeta.Series.Part3
public import Theorem.Nat.MultipleZeta.Series
public import Def.MathlibExtTest.NumberTheory.MultipleZeta.Series
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/MultipleZeta/Series.lean -/
namespace MetaMathlibExt.MultipleZeta

example : Index.empty.entries = [] := by simp [Index.empty, Index.entries]

example : Index.empty.weight = 0 := by simp [Index.empty, Index.weight]

example : Index.empty.depth = 0 := by simp [Index.empty, Index.depth]

example : admissibleIndex.IsAdmissibleOrEmpty := by
  left
  simp [admissibleIndex, Index.IsAdmissible]

example : ¬nonadmissibleIndex.IsAdmissibleOrEmpty := by
  simp [nonadmissibleIndex, Index.IsAdmissibleOrEmpty, Index.IsAdmissible, Index.depth]

example : (admissibleIndex.entry ⟨0, by decide⟩ : ℕ) = 2 :=
  rfl

example : (depthTwoIndex.entry ⟨0, by decide⟩ : ℕ) = 2 :=
  rfl

example : (depthTwoIndex.entry ⟨1, by decide⟩ : ℕ) = 1 :=
  rfl

example : (mOne.1 ⟨0, by decide⟩ : ℕ) = 1 :=
  rfl

example : (mTwo.1 ⟨0, by decide⟩ : ℕ) = 2 :=
  rfl

example : (mTwo.1 ⟨1, by decide⟩ : ℕ) = 1 :=
  rfl

example (m : StrictDecreasingTuple 2) :
  (m.1 ⟨1, by decide⟩ : ℕ) < (m.1 ⟨0, by decide⟩ : ℕ) := by
  exact m.2 (by decide)

example (index : Index) (m : StrictDecreasingTuple index.depth) :
  strictSummand index m =
    (∏ i : Fin index.depth, ((m.1 i : ℕ) : ℝ) ^ (index.entry i : ℕ))⁻¹ :=
  rfl

example : strictValue Index.empty (.inr Index.empty_depth) = 1 := by
  apply strictValue_empty

end MetaMathlibExt.MultipleZeta
