import Direct300.Schedule

namespace Direct300.S6992

def slice : Slice := ⟨24269116767, 24272431024, 81401668578, 81413312529, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207142 := by decide +kernel

def plan : Schedule 24269116767 24272431024 81401668578 81413312529 :=
  .leaf slice bounds.1

end Direct300.S6992
