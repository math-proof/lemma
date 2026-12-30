module
public import Abbrev.MetaMathlibExt.Type.Lt0.Nat
@[expose] public section


namespace MetaMathlibExt

abbrev ZagPlaneConfigDiagonal (n : ℕ) (hn : 0 < n) (k : ℕ) :=
  {p : ZagAnchoredOrder n hn × Equiv.Perm (Fin n) //
    cycleQuotientCount (zagDiagonal p.1.1 p.2) = k}

end MetaMathlibExt
