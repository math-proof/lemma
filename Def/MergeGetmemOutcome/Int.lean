module
public import Def.CPythonListsort.Code.Transcription.TempStorageInvariant
public import Def.CPythonListsort.Code.Transcription.MergeMemory
public import Inductive.CPythonListsort.MergeGetmemOutcome.reused.grown.guardRejected
@[expose] public section


/-- C integer returned on each modeled path. Both successful paths return zero;
the deterministic allocation-size rejection returns minus one. -/
def CPythonListsort.MergeGetmemOutcome.returnCode : MergeGetmemOutcome → Int
  | .reused | .grown => 0
  | .guardRejected => -1
