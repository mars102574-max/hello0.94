import Direct300.Schedule

namespace Direct300.S2448

def slice : Slice := ⟨8917517801, 8920989811, 28489524055, 28501169064, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217001 := by decide +kernel

def plan : Schedule 8917517801 8920989811 28489524055 28501169064 :=
  .leaf slice bounds.1

end Direct300.S2448
