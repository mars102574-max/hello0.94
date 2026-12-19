import Direct300.Schedule

namespace Direct300.S5871

def slice : Slice := ⟨20540124730, 20543464222, 68348801297, 68360445246, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208719 := by decide +kernel

def plan : Schedule 20540124730 20543464222 68348801297 68360445246 :=
  .leaf slice bounds.1

end Direct300.S5871
