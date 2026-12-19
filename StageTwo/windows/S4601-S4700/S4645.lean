import Direct300.Schedule

namespace Direct300.S4645

def slice : Slice := ⟨16425682983, 16429056897, 54073319323, 54084963272, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210870 := by decide +kernel

def plan : Schedule 16425682983 16429056897 54073319323 54084963272 :=
  .leaf slice bounds.1

end Direct300.S4645
