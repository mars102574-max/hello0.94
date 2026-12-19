import Direct300.Schedule

namespace Direct300.S4029

def slice : Slice := ⟨14340859572, 14344255045, 46900283962, 46911928973, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212218 := by decide +kernel

def plan : Schedule 14340859572 14344255045 46900283962 46911928973 :=
  .leaf slice bounds.1

end Direct300.S4029
