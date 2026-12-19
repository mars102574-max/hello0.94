import Direct300.Schedule

namespace Direct300.S6398

def slice : Slice := ⟨22296708805, 22300035836, 74485162633, 74496806582, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207940 := by decide +kernel

def plan : Schedule 22296708805 22300035836 74485162633 74496806582 :=
  .leaf slice bounds.1

end Direct300.S6398
