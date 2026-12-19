import Direct300.Schedule

namespace Direct300.S5784

def slice : Slice := ⟨20249493544, 20252835210, 67335777696, 67347421647, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208855 := by decide +kernel

def plan : Schedule 20249493544 20252835210 67335777696 67347421647 :=
  .leaf slice bounds.1

end Direct300.S5784
