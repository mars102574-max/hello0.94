import Direct300.Schedule

namespace Direct300.S1035

def slice : Slice := ⟨3928203867, 3931812325, 12037199064, 12048831033, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225529 := by decide +kernel

def plan : Schedule 3928203867 3931812325 12037199064 12048831033 :=
  .leaf slice bounds.1

end Direct300.S1035
