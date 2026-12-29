module
public import Def.Combinatorics.Words.LyndonWord.Part8
@[expose] public section


namespace MetaMathlibExt

instance {r : ℕ} (degree : Fin r → ℕ) : Finite (PrimitiveWordsOfContent degree) :=
  Finite.of_injective (fun w => w.1) fun _ _ h => Subtype.ext h

end MetaMathlibExt
