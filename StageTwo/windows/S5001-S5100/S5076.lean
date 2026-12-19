import Direct300.Schedule

namespace Direct300.S5076

def slice : Slice := ⟨17876973535, 17880334328, 59091861519, 59103505468, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210050 := by decide +kernel

def plan : Schedule 17876973535 17880334328 59091861519 59103505468 :=
  .leaf slice bounds.1

end Direct300.S5076
