module
public import Def.Dynamics.MarkovRewardProcess.Part3
@[expose] public section


namespace FiniteMRP

section

variable {S : Type u} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (MRP : FiniteMRP S)
variable [Nonempty S]

instance : StochasticVec MRP.μ :=
  (Matrix.Any_And_Stationary.of.RowStochastic (P := MRP.P)).choose_spec.1

instance : Stationary MRP.μ MRP.P :=
  (Matrix.Any_And_Stationary.of.RowStochastic (P := MRP.P)).choose_spec.2

end

end FiniteMRP
