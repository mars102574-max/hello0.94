import Direct300.Schedule

namespace Direct300.S0950

def slice : Slice := ⟨3620868245, 3624491268, 11048481647, 11060113614, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 226439 := by decide +kernel

def plan : Schedule 3620868245 3624491268 11048481647 11060113614 :=
  .leaf slice bounds.1

end Direct300.S0950
