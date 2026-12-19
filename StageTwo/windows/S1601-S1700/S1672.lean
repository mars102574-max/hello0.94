import Direct300.Schedule

namespace Direct300.S1672

def slice : Slice := ⟨6201215222, 6204748118, 19452996738, 19464641748, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220806 := by decide +kernel

def plan : Schedule 6201215222 6204748118 19452996738 19464641748 :=
  .leaf slice bounds.1

end Direct300.S1672
