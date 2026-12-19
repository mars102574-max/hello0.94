import Direct300.Schedule

namespace Direct300.S7745

def slice : Slice := ⟨26759161217, 26762460874, 90169562482, 90181206429, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206229 := by decide +kernel

def plan : Schedule 26759161217 26762460874 90169562482 90181206429 :=
  .leaf slice bounds.1

end Direct300.S7745
