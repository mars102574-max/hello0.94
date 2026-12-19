import Direct300.Schedule

namespace Direct300.S1074

def slice : Slice := ⟨4068814128, 4072416335, 12490845876, 12502477849, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 225138 := by decide +kernel

def plan : Schedule 4068814128 4072416335 12490845876 12502477849 :=
  .leaf slice bounds.1

end Direct300.S1074
