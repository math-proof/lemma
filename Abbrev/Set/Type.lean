module
public import Instance.Analysis.Section_3_1
@[expose] public section


namespace Chapter3

/--
  This defines the subtype {lean}`A.toSubtype` for any {lean}`A:Set`.
  Note that {lean}`A.toSubtype` gives you a type, similar to how {name}`Object` or {name}`Set` are types.
  A value {given (type := "A.toSubtype")}`x'` of type {lean}`A.toSubtype` combines some {given}`x: Object` with a proof that {given}`hx: x ∈ A`.

  To produce an element {name}`x'` of this subtype, use {lean (type := "A.toSubtype")}`⟨ x, hx ⟩`, where {lean}`x: Object` and {lean}`hx: x ∈ A`.
  The object {name}`x` associated to a subtype element {name}`x'` is recovered as {lean}`x'.val`, and
  the property {name}`hx` that {name}`x` belongs to {name}`A` is recovered as {lean}`x'.property`.
-/
abbrev SetTheory.Set.toSubtype [SetTheory] (A:Set) := Subtype (fun x ↦ x ∈ A)

end Chapter3
