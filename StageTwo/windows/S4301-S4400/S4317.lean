import Direct300.Schedule

namespace Direct300.S4317

def slice : Slice := ⟨15317252457, 15320637584, 50254046678, 50265691688, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211571 := by decide +kernel

def plan : Schedule 15317252457 15320637584 50254046678 50265691688 :=
  .leaf slice bounds.1

end Direct300.S4317
