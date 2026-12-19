import Direct300.Schedule

namespace Direct300.S7721

def slice : Slice := ⟨26679963919, 26683264018, 89890107695, 89901751644, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206257 := by decide +kernel

def plan : Schedule 26679963919 26683264018 89890107695 89901751644 :=
  .leaf slice bounds.1

end Direct300.S7721
