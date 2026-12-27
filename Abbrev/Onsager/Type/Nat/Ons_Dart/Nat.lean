module
public import Def.StatisticalMechanics.Code.Onsager.TurningTelescope
@[expose] public section


namespace StatMech.Onsager

abbrev ons_DecRootedAtomBounded
    (L : ℕ) (d : ons_Dart L) (N : ℕ) : Type :=
  Σ r : Fin N, {loop : Fin (r.val + 1) → ons_Dart L //
    loop 0 = d ∧ ∀ k, loop k ≠ ons_dartRev L d}

end StatMech.Onsager
