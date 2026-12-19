import Direct300.Schedule

namespace Direct300.S4498

def slice : Slice := ⟨15929365933, 15932744627, 52361658763, 52373302712, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211169 := by decide +kernel

def plan : Schedule 15929365933 15932744627 52361658763 52373302712 :=
  .leaf slice bounds.1

end Direct300.S4498
