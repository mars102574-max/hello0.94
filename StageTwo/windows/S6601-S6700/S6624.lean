import Direct300.Schedule

namespace Direct300.S6624

def slice : Slice := ⟨23048051086, 23051373111, 77116695197, 77128339146, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207627 := by decide +kernel

def plan : Schedule 23048051086 23051373111 77116695197 77128339146 :=
  .leaf slice bounds.1

end Direct300.S6624
