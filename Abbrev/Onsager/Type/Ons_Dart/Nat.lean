module
public import Def.StatisticalMechanics.Code.Onsager.TurningTelescope
@[expose] public section


namespace StatMech.Onsager

abbrev ons_DecRootedAtom
    (L : ℕ) (d : ons_Dart L) :=
  Σ n : ℕ, {loop : Fin (n + 1) → ons_Dart L //
    loop 0 = d ∧ ∀ k, loop k ≠ ons_dartRev L d}

end StatMech.Onsager
