import Direct300.Schedule

namespace Direct300.S7924

def slice : Slice := ⟨27349510033, 27352806447, 92253829424, 92265473375, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206026 := by decide +kernel

def plan : Schedule 27349510033 27352806447 92253829424 92265473375 :=
  .leaf slice bounds.1

end Direct300.S7924
