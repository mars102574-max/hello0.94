import Direct300.Schedule

namespace Direct300.S8093

def slice : Slice := ⟨27906351758, 27909645181, 94221656875, 94233300824, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205839 := by decide +kernel

def plan : Schedule 27906351758 27909645181 94221656875 94233300824 :=
  .leaf slice bounds.1

end Direct300.S8093
