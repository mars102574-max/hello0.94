import Direct300.Schedule

namespace Direct300.S5922

def slice : Slice := ⟨20710407326, 20713745560, 68942642716, 68954286665, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208640 := by decide +kernel

def plan : Schedule 20710407326 20713745560 68942642716 68954286665 :=
  .leaf slice bounds.1

end Direct300.S5922
