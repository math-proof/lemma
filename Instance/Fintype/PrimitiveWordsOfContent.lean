module
public import Instance.Finite.PrimitiveWordsOfContent
@[expose] public section


namespace MetaMathlibExt

noncomputable instance {r : ℕ} (degree : Fin r → ℕ) :
    Fintype (PrimitiveWordsOfContent degree) :=
  Fintype.ofFinite _

end MetaMathlibExt
