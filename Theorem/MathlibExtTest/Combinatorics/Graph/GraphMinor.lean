/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/Graph/GraphMinor.lean -/
module

public import Def.Combinatorics.Graph.GraphMinor
public import Lemma.Finset.Graph.GraphMinor

public section

namespace MathlibExtTest.Combinatorics.Graph.GraphMinor

-- Reflexivity: every graph is a minor of itself.
example (G : MetaMathlibExt.FinGraph) : MetaMathlibExt.IsMinor G G :=
  Finset.Graph.GraphMinor.isMinor_refl (G := G)

-- Transitivity through an intermediate minor.
example {H K G : MetaMathlibExt.FinGraph} :
    MetaMathlibExt.IsMinor H K → MetaMathlibExt.IsMinor K G →
      MetaMathlibExt.IsMinor H G :=
  Finset.Graph.GraphMinor.isMinor_trans

-- The identity relabelling is a one-step isomorphism minor.
example (G : MetaMathlibExt.FinGraph) : MetaMathlibExt.IsMinor G G :=
  Finset.Graph.GraphMinor .refl

end MathlibExtTest.Combinatorics.Graph.GraphMinor
