import Direct300.Schedule

namespace Direct300.S0447

def slice : Slice := ⟨1769471524, 1773227773, 5197600928, 5209232899, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234766 := by decide +kernel

def plan : Schedule 1769471524 1773227773 5197600928 5209232899 :=
  .leaf slice bounds.1

end Direct300.S0447
