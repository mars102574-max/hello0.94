import Direct300.Schedule

namespace Direct300.S5870

def slice : Slice := ⟨20536785213, 20540124730, 68337157346, 68348801297, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208720 := by decide +kernel

def plan : Schedule 20536785213 20540124730 68337157346 68348801297 :=
  .leaf slice bounds.1

end Direct300.S5870
