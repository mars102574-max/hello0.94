import Direct300.Schedule

namespace Direct300.S6128

def slice : Slice := ⟨21397571578, 21400904848, 71341296293, 71352940242, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208330 := by decide +kernel

def plan : Schedule 21397571578 21400904848 71341296293 71352940242 :=
  .leaf slice bounds.1

end Direct300.S6128
