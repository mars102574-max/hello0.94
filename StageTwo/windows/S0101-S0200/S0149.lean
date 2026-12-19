import Direct300.Schedule

namespace Direct300.S0149

def slice : Slice := ⟨622373681, 626348284, 1724643798, 1736292312, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 248413 := by decide +kernel

def plan : Schedule 622373681 626348284 1724643798 1736292312 :=
  .leaf slice bounds.1

end Direct300.S0149
