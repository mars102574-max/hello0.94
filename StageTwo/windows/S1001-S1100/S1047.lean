import Direct300.Schedule

namespace Direct300.S1047

def slice : Slice := ⟨3971494612, 3975101119, 12176782700, 12188414668, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225407 := by decide +kernel

def plan : Schedule 3971494612 3975101119 12176782700 12188414668 :=
  .leaf slice bounds.1

end Direct300.S1047
