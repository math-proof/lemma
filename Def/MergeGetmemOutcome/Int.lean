module
public import Inductive.CPythonListsort.Code.Transcription.MergeMemory.Part2
@[expose] public section


/-- C integer returned on each modeled path. Both successful paths return zero;
the deterministic allocation-size rejection returns minus one. -/
def CPythonListsort.MergeGetmemOutcome.returnCode : MergeGetmemOutcome → Int
  | .reused | .grown => 0
  | .guardRejected => -1
