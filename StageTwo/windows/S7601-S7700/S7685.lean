import Direct300.Schedule

namespace Direct300.S7685

def slice : Slice := ⟨26561148076, 26564448840, 89470925517, 89482569468, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206298 := by decide +kernel

def plan : Schedule 26561148076 26564448840 89470925517 89482569468 :=
  .leaf slice bounds.1

end Direct300.S7685
