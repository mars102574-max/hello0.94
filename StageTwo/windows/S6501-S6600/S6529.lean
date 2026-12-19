import Direct300.Schedule

namespace Direct300.S6529

def slice : Slice := ⟨22732359075, 22735683181, 76010520005, 76022163954, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207757 := by decide +kernel

def plan : Schedule 22732359075 22735683181 76010520005 76022163954 :=
  .leaf slice bounds.1

end Direct300.S6529
