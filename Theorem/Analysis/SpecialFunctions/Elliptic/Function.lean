module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Def.Analysis.SpecialFunctions.Elliptic.Function.Part2
public import Structure.PeriodPair.IsEllipticFunction.Meromorphic.IsLatticePeriodic

/-!
# Elliptic functions
-/

public section


namespace PeriodPair

theorem isLatticePeriodic_const (L : PeriodPair) (c : ℂ) :
    L.IsLatticePeriodic fun _ ↦ c :=
  fun _ _ ↦ rfl

theorem IsEllipticFunction.const (L : PeriodPair) (c : ℂ) :
    L.IsEllipticFunction fun _ ↦ c :=
  ⟨Meromorphic.const c, isLatticePeriodic_const L c⟩

theorem IsEllipticFunction.add {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g) :
    L.IsEllipticFunction (f + g) :=
  ⟨hf.meromorphic.add hg.meromorphic, fun ω ↦ (hf.periodic ω).add (hg.periodic ω)⟩

theorem IsEllipticFunction.mul {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g) :
    L.IsEllipticFunction (f * g) :=
  ⟨hf.meromorphic.mul hg.meromorphic, fun ω ↦ (hf.periodic ω).mul (hg.periodic ω)⟩

end PeriodPair
