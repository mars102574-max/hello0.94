import Direct300.Schedule

namespace Direct300.S5427

def slice : Slice := ⟨19054872301, 19058223273, 63178887759, 63190531709, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209436 := by decide +kernel

def plan : Schedule 19054872301 19058223273 63178887759 63190531709 :=
  .leaf slice bounds.1

end Direct300.S5427
