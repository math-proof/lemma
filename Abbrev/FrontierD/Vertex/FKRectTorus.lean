module
public import Abbrev.StatisticalMechanics.Code.FrontierD.FKRectTorusMedial
@[expose] public section


namespace StatMech.FrontierD

abbrev fkRectOrigin (R : FKRectTorus) : R.Vertex :=
  ((⟨0, R.width_pos⟩ : Fin R.width),
    (⟨0, R.height_pos⟩ : Fin R.height))

end StatMech.FrontierD
