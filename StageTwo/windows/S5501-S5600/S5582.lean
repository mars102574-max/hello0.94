import Direct300.Schedule

namespace Direct300.S5582

def slice : Slice := ⟨19573954059, 19577300911, 64983699918, 64995343868, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209179 := by decide +kernel

def plan : Schedule 19573954059 19577300911 64983699918 64995343868 :=
  .leaf slice bounds.1

end Direct300.S5582
