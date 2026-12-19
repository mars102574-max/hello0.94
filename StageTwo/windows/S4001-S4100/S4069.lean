import Direct300.Schedule

namespace Direct300.S4069

def slice : Slice := ⟨14476649488, 14480043477, 47366084338, 47377729348, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212125 := by decide +kernel

def plan : Schedule 14476649488 14480043477 47366084338 47377729348 :=
  .leaf slice bounds.1

end Direct300.S4069
