import Direct300.Schedule

namespace Direct300.S6867

def slice : Slice := ⟨23854672190, 23857989034, 79946174905, 79957818853, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207303 := by decide +kernel

def plan : Schedule 23854672190 23857989034 79946174905 79957818853 :=
  .leaf slice bounds.1

end Direct300.S6867
