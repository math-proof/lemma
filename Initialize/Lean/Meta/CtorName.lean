module

public import Lean
public import Def.Lean.Meta.CtorName
meta import Lean
public meta import Def.Lean.Meta.CtorName
public section

open Lean Elab Command Parser.Term

export CtorName (ctorName)


-- `meta` is required: only meta-marked `[init]` decls are exported to the
-- .olean and run when this module is imported (see Lean.Compiler.InitAttr).
meta section

initialize
  registerDerivingHandler ``CtorName fun indNames => do
    indNames.forM mkCtorName
    return true

initialize registerBuiltinAttribute {
  name := `mkCtorName
  descr := "Generate the CtorName instance and the ctorName projection for an inductive type"
  applicationTime := .afterCompilation
  add := fun declName _ _ => do
    liftCommandElabM do
      -- liftCommandElabM starts a fresh scope with isPublic := false; without
      -- restoring visibility the generated helpers would be private, not exported.
      withScope (fun s => { s with isPublic := !isPrivateName declName }) (mkCtorName declName)
}

end
