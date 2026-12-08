module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt


meta import Initialize.Tactic.Attr.Basic
@[expose] public section


namespace GetElem

/-- `f[i]` with `i : Fin n` on `f : Fin n → α` is `f i`.

This holds definitionally through core's `Fin.instGetElemFinVal` lift of the Nat instance together
with `get_elem_tactic` discharging `i.1 < n` by `i.2`; no dedicated `Fin n`-indexed instance is
needed (adding one clashes with the core lift and breaks `(Fin.castAdd d)[a]`-style reads). -/
@[simp, comm] theorem fin {n : ℕ} (f : Fin n → α) (i : Fin n) :
    f[i] = f i :=
  rfl

end GetElem
