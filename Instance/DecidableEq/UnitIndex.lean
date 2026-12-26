module
public import Def.FC.OeisA211417_supercongruence_solution
@[expose] public section


namespace OeisA211417

noncomputable instance unitIndexDecidableEq (p k : ℕ) :
    DecidableEq (unitIndex p k) := Classical.decEq _

end OeisA211417
