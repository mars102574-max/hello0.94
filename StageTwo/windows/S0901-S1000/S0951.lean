import Direct300.Schedule

namespace Direct300.S0951

def slice : Slice := ⟨3624491268, 3628114113, 11060113614, 11071745586, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226428 := by decide +kernel

def plan : Schedule 3624491268 3628114113 11060113614 11071745586 :=
  .leaf slice bounds.1

end Direct300.S0951
