module
public import Inductive.v1.Atlas.EllipticCurves.code.ECM
@[expose] public section


/-- `ECMResult.isSuccess` is `True` exactly when the result is a factor, `False` on failure. -/
def ECMResult.isSuccess {N : ℕ} : ECMResult N → Prop
  | ECMResult.factor _ _ _ _ => True
  | ECMResult.failure => False
