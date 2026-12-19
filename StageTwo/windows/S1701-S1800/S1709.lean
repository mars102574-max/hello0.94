import Direct300.Schedule

namespace Direct300.S1709

def slice : Slice := ⟨6331868169, 6335397513, 19883862089, 19895507099, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220584 := by decide +kernel

def plan : Schedule 6331868169 6335397513 19883862089 19895507099 :=
  .leaf slice bounds.1

end Direct300.S1709
