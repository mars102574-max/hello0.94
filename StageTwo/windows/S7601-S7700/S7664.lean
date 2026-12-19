import Direct300.Schedule

namespace Direct300.S7664

def slice : Slice := ⟨26491827766, 26495128919, 89226402580, 89238046530, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206323 := by decide +kernel

def plan : Schedule 26491827766 26495128919 89226402580 89238046530 :=
  .leaf slice bounds.1

end Direct300.S7664
