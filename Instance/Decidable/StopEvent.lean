module
public import Def.StatisticalMechanics.Code.Onsager.ChordCut.Part4
@[expose] public section


namespace StatMech.Onsager.ChordCut

instance (D : BoxData) (w : Pt) (k : ℕ) : Decidable (stopEvent D w k) := by
  unfold stopEvent; infer_instance

end StatMech.Onsager.ChordCut
