import Direct300.Schedule

namespace Direct300.S4578

def slice : Slice := ⟨16199557558, 16202933631, 53293174712, 53304818665, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 211005 := by decide +kernel

def plan : Schedule 16199557558 16202933631 53293174712 53304818665 :=
  .leaf slice bounds.1

end Direct300.S4578
