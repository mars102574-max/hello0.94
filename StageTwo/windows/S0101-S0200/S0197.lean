import Direct300.Schedule

namespace Direct300.S0197

def slice : Slice := ⟨811772680, 815694870, 2283807706, 2295467975, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 245137 := by decide +kernel

def plan : Schedule 811772680 815694870 2283807706 2295467975 :=
  .leaf slice bounds.1

end Direct300.S0197
