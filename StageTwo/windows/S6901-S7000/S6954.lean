import Direct300.Schedule

namespace Direct300.S6954

def slice : Slice := ⟨24143159797, 24146474834, 80959198503, 80970842449, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207190 := by decide +kernel

def plan : Schedule 24143159797 24146474834 80959198503 80970842449 :=
  .leaf slice bounds.1

end Direct300.S6954
