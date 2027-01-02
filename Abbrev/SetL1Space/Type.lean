module
public import Class.Probability.Process.StochasticProcessTypes
@[expose] public section


abbrev Simplex.{u} (S : Type u) [Fintype S] :=
  {x : l1Space S | StochasticVec (WithLp.ofLp x)}
