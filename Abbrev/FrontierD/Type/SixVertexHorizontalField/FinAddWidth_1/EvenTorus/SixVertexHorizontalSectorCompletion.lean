module
public import Abbrev.FrontierD.Type.SixVertexHorizontalField.EvenTorus
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexHorizontalSectorCompletion
    (T : EvenTorus) (sector : Fin (T.width + 1))
    (horizontal : SixVertexHorizontalField T) :=
  {completion : SixVertexVerticalCompletion T horizontal //
    sixVertexUpCount
      (svTorusVerticalRows T
        (sixVertexArrowsOfFields horizontal completion.1)
      (svFinLast T.height_pos)) = sector.val}

end StatMech.FrontierD
