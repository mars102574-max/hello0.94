import Direct300.Schedule

namespace Direct300.S8845

def slice : Slice := ⟨30378223576, 30381504465, 102977906828, 102989550778, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205056 := by decide +kernel

def plan : Schedule 30378223576 30381504465 102977906828 102989550778 :=
  .leaf slice bounds.1

end Direct300.S8845
