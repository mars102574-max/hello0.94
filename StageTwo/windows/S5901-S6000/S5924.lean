import Direct300.Schedule

namespace Direct300.S5924

def slice : Slice := ⟨20717083769, 20720421954, 68965930612, 68977574562, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208637 := by decide +kernel

def plan : Schedule 20717083769 20720421954 68965930612 68977574562 :=
  .leaf slice bounds.1

end Direct300.S5924
