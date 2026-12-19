import Direct300.Schedule

namespace Direct300.S0185

def slice : Slice := ⟨764661263, 768592047, 2143990288, 2155638799, 11648511⟩

theorem bounds : slice.Valid ∧ slice.pages = 245674 := by decide +kernel

def plan : Schedule 764661263 768592047 2143990288 2155638799 :=
  .leaf slice bounds.1

end Direct300.S0185
