import Direct300.Schedule

namespace Direct300.S5288

def slice : Slice := ⟨18588822165, 18592176942, 61560378790, 61572022743, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209674 := by decide +kernel

def plan : Schedule 18588822165 18592176942 61560378790 61572022743 :=
  .leaf slice bounds.1

end Direct300.S5288
