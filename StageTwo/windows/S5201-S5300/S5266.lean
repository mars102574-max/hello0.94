import Direct300.Schedule

namespace Direct300.S5266

def slice : Slice := ⟨18515010055, 18518365443, 61304211906, 61315855854, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209712 := by decide +kernel

def plan : Schedule 18515010055 18518365443 61304211906 61315855854 :=
  .leaf slice bounds.1

end Direct300.S5266
