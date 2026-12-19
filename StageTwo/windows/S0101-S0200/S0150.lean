import Direct300.Schedule

namespace Direct300.S0150

def slice : Slice := ⟨626348284, 630321518, 1736292312, 1747940825, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 248328 := by decide +kernel

def plan : Schedule 626348284 630321518 1736292312 1747940825 :=
  .leaf slice bounds.1

end Direct300.S0150
