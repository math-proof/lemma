module
public import Def.Analysis.Misc.erdos_613.Part7
@[expose] public section
open Classical


namespace PikhurkoN5

noncomputable instance : DecidablePred isB1 := by intro v; cases v <;> infer_instance

end PikhurkoN5
