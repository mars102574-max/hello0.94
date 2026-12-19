import Direct300.Schedule

namespace Direct300.S6755

def slice : Slice := ⟨23483052523, 23486371730, 78642052571, 78653696520, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207451 := by decide +kernel

def plan : Schedule 23483052523 23486371730 78642052571 78653696520 :=
  .leaf slice bounds.1

end Direct300.S6755
