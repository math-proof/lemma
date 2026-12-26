module
public import Instance.Analysis.Misc.erdos_613
@[expose] public section


namespace PikhurkoN5

noncomputable instance : DecidablePred inBlock1 := by intro v; cases v <;> infer_instance

end PikhurkoN5
