module
public import Def.OeisA108081.ListBool.ListBool
@[expose] public section


namespace OeisA108081

def canonicalGlue (ps : List Bool × List Bool) : List Bool :=
  stripEnds (ps.1 ++ [false, false, false] ++ ps.2)

def badGlue (qt : List Bool × List Bool) : List Bool :=
  qt.1 ++ [false, false, false] ++ qt.2

end OeisA108081
