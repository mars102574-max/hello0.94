import Direct300.Schedule

namespace Direct300.S0119

def slice : Slice := ⟨502442620, 506463792, 1375188391, 1386836906, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 251324 := by decide +kernel

def plan : Schedule 502442620 506463792 1375188391 1386836906 :=
  .leaf slice bounds.1

end Direct300.S0119
