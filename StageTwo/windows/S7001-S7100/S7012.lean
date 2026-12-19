import Direct300.Schedule

namespace Direct300.S7012

def slice : Slice := ⟨24335398007, 24338711854, 81634547568, 81646191517, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207116 := by decide +kernel

def plan : Schedule 24335398007 24338711854 81634547568 81646191517 :=
  .leaf slice bounds.1

end Direct300.S7012
