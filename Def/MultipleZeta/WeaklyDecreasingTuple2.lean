module
public import Abbrev.MultipleZeta.Type.Nat
@[expose] public section


def MetaMathlibExt.MultipleZeta.mWeakTwo : WeaklyDecreasingTuple 2 :=
  ⟨fun _ => ⟨1, by decide⟩, fun _ _ _ => le_rfl⟩
