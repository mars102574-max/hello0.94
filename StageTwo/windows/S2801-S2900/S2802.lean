import Direct300.Schedule

namespace Direct300.S2802

def slice : Slice := ⟨10142797507, 10146248438, 32611857395, 32623502405, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215684 := by decide +kernel

def plan : Schedule 10142797507 10146248438 32611857395 32623502405 :=
  .leaf slice bounds.1

end Direct300.S2802
