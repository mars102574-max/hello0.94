import Direct300.Schedule

namespace Direct300.S7684

def slice : Slice := ⟨26557847294, 26561148076, 89459281567, 89470925517, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206299 := by decide +kernel

def plan : Schedule 26557847294 26561148076 89459281567 89470925517 :=
  .leaf slice bounds.1

end Direct300.S7684
