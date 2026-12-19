import Direct300.Schedule

namespace Direct300.S1557

def slice : Slice := ⟨5794267286, 5797811795, 18113820657, 18125465665, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221532 := by decide +kernel

def plan : Schedule 5794267286 5797811795 18113820657 18125465665 :=
  .leaf slice bounds.1

end Direct300.S1557
