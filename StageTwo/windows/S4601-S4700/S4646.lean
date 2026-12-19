import Direct300.Schedule

namespace Direct300.S4646

def slice : Slice := ⟨16429056897, 16432430779, 54084963272, 54096607222, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210868 := by decide +kernel

def plan : Schedule 16429056897 16432430779 54084963272 54096607222 :=
  .leaf slice bounds.1

end Direct300.S4646
