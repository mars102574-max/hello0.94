import Direct300.Schedule

namespace Direct300.S0446

def slice : Slice := ⟨1765714865, 1769471524, 5185968957, 5197600928, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234792 := by decide +kernel

def plan : Schedule 1765714865 1769471524 5185968957 5197600928 :=
  .leaf slice bounds.1

end Direct300.S0446
