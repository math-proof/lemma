module
public import Def.Combinatorics.Enumerative.W4PathDominoTilings.Part3
@[expose] public section


namespace MetaMathlibExt

instance tilingFintype : ∀ (m : ℕ) (S : Finset (Fin 4)), Fintype (Tiling m S)
  | 0, _ => PLift.fintypeProp _
  | (m + 1), _ =>
      @Sigma.instFintype _ _ (fun S =>
        @instFintypeProd _ _ (PLift.fintypeProp _)
          (@instFintypeProd _ _ (tilingFintype m S) (horizFintype _))) inferInstance

end MetaMathlibExt
