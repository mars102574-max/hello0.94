import Direct300.Schedule

namespace Direct300.S5607

def slice : Slice := ⟨19657617516, 19660963715, 65274798652, 65286442602, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209138 := by decide +kernel

def plan : Schedule 19657617516 19660963715 65274798652 65286442602 :=
  .leaf slice bounds.1

end Direct300.S5607
