import Direct300.Schedule

namespace Direct300.S8846

def slice : Slice := ⟨30381504465, 30384785338, 102989550778, 103001194728, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205055 := by decide +kernel

def plan : Schedule 30381504465 30384785338 102989550778 103001194728 :=
  .leaf slice bounds.1

end Direct300.S8846
