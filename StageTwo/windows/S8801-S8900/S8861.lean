import Direct300.Schedule

namespace Direct300.S8861

def slice : Slice := ⟨30430715890, 30433996525, 103164210017, 103175853967, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205040 := by decide +kernel

def plan : Schedule 30430715890 30433996525 103164210017 103175853967 :=
  .leaf slice bounds.1

end Direct300.S8861
