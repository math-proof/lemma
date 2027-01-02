module
public import Lemma.Rat.IsCauSeqAbs.IsCauchy
@[expose] public section


namespace Chapter5

abbrev Sequence.IsCauchy.CauSeq {a: ℕ → ℚ} : (ha: IsCauchy a) → CauSeq ℚ _root_.abs :=
  (⟨a, ·.to_IsCauSeq⟩)

end Chapter5
