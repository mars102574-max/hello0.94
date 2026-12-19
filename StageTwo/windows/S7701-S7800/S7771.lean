import Direct300.Schedule

namespace Direct300.S7771

def slice : Slice := ⟨26844946362, 26848245543, 90472305168, 90483949114, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206199 := by decide +kernel

def plan : Schedule 26844946362 26848245543 90472305168 90483949114 :=
  .leaf slice bounds.1

end Direct300.S7771
