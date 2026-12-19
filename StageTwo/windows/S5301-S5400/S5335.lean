import Direct300.Schedule

namespace Direct300.S5335

def slice : Slice := ⟨18746466734, 18749820211, 62107644415, 62119288362, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209593 := by decide +kernel

def plan : Schedule 18746466734 18749820211 62107644415 62119288362 :=
  .leaf slice bounds.1

end Direct300.S5335
