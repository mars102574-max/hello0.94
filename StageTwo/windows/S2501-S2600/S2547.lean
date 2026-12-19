import Direct300.Schedule

namespace Direct300.S2547

def slice : Slice := ⟨9260940115, 9264405912, 29642379988, 29654025000, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216613 := by decide +kernel

def plan : Schedule 9260940115 9264405912 29642379988 29654025000 :=
  .leaf slice bounds.1

end Direct300.S2547
