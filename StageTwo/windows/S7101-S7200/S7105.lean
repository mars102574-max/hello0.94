import Direct300.Schedule

namespace Direct300.S7105

def slice : Slice := ⟨24643498769, 24646810728, 82717434864, 82729078810, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206998 := by decide +kernel

def plan : Schedule 24643498769 24646810728 82717434864 82729078810 :=
  .leaf slice bounds.1

end Direct300.S7105
