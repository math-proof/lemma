module
public import Theorem.v1.Atlas.Buildings.code.AffineCoxeter.AffineCriterion
@[expose] public section
open Finset BigOperators CoxeterGroup TitsCone


section

variable {B : Type*} [DecidableEq B] [Fintype B]

/-- Instance form of `chamberChasingProperty_instance`. -/
noncomputable instance (M : CoxeterMatrix B) [RootSystemData M] :
    ChamberChasingProperty M := chamberChasingProperty_instance M

end
