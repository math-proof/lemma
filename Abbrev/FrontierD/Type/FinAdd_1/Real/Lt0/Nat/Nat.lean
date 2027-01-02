module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertex.Part9
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexFiniteTorus.Part2
public import Abbrev.FrontierD.Type.Real.Lt0.Nat.Nat
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexPeriodicRowsInSector
    (N M : ℕ) (hM : 0 < M) (c : ℝ) (n : Fin (N + 1)) :=
  {x : SixVertexPeriodicRows N M hM c //
    sixVertexUpCount (x.1 ⟨0, hM⟩) = n.val}

end StatMech.FrontierD
