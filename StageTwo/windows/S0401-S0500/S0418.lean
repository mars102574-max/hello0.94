import Direct300.Schedule

namespace Direct300.S0418

def slice : Slice := ⟨1660357791, 1664126353, 4860273808, 4871905777, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235536 := by decide +kernel

def plan : Schedule 1660357791 1664126353 4860273808 4871905777 :=
  .leaf slice bounds.1

end Direct300.S0418
