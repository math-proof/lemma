module
public import Instance.ContinuousSMul.AbsGaloisGroup.ECurvePointsAlgClosure
public import Abbrev.Type.Type
@[expose] public section


/-- The realisation of the Weil-Châtelet group via Galois cohomology:
$H^1(\mathrm{Gal}(\bar k/k), E(\bar k))$. -/
noncomputable abbrev WeilChateletGroupReal (k : Type*) [Field k] (W : WeierstrassCurve k) :=
  GaloisCohomology.H1 (AbsGaloisGroup k) (ECurvePointsAlgClosure k W)
