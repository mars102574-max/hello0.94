import Direct300.Schedule

namespace Direct300.S4374

def slice : Slice := ⟨15510148786, 15513531646, 50917809036, 50929452985, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211429 := by decide +kernel

def plan : Schedule 15510148786 15513531646 50917809036 50929452985 :=
  .leaf slice bounds.1

end Direct300.S4374
