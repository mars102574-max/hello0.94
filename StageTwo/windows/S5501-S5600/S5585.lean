import Direct300.Schedule

namespace Direct300.S5585

def slice : Slice := ⟨19583994536, 19587341309, 65018631765, 65030275714, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209174 := by decide +kernel

def plan : Schedule 19583994536 19587341309 65018631765 65030275714 :=
  .leaf slice bounds.1

end Direct300.S5585
