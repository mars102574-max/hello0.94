import Direct300.Schedule

namespace Direct300.S5605

def slice : Slice := ⟨19650925040, 19654271291, 65251510755, 65263154704, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209141 := by decide +kernel

def plan : Schedule 19650925040 19654271291 65251510755 65263154704 :=
  .leaf slice bounds.1

end Direct300.S5605
