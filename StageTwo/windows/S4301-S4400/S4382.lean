import Direct300.Schedule

namespace Direct300.S4382

def slice : Slice := ⟨15537210713, 15540593300, 51010960631, 51022604579, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211412 := by decide +kernel

def plan : Schedule 15537210713 15540593300 51010960631 51022604579 :=
  .leaf slice bounds.1

end Direct300.S4382
