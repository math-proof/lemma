module
public import Instance.DecidablePred.RrGoodLe
@[expose] public section


/-- Truncated restricted-partition generating series. -/
noncomputable def Nat.rrFB' (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun N =>
    (((Nat.Partition.restricted N
      (MathlibExt.Combinatorics.Enumerative.Partition.RogersRamanujanWanted.rrGoodLe n)).card : ℕ) : ℚ)
