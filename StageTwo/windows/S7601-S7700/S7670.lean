import Direct300.Schedule

namespace Direct300.S7670

def slice : Slice := ⟨26511634403, 26514935444, 89296266276, 89307910224, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206316 := by decide +kernel

def plan : Schedule 26511634403 26514935444 89296266276 89307910224 :=
  .leaf slice bounds.1

end Direct300.S7670
