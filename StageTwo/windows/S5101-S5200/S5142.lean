import Direct300.Schedule

namespace Direct300.S5142

def slice : Slice := ⟨18098723917, 18102082808, 59860362180, 59872006129, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209931 := by decide +kernel

def plan : Schedule 18098723917 18102082808 59860362180 59872006129 :=
  .leaf slice bounds.1

end Direct300.S5142
