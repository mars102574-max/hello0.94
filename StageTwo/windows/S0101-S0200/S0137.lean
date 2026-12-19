import Direct300.Schedule

namespace Direct300.S0137

def slice : Slice := ⟨574567813, 578559681, 1584861636, 1596510150, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 249492 := by decide +kernel

def plan : Schedule 574567813 578559681 1584861636 1596510150 :=
  .leaf slice bounds.1

end Direct300.S0137
