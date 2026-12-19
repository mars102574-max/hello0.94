import Direct300.Schedule

namespace Direct300.S5583

def slice : Slice := ⟨19577300911, 19580647736, 64995343868, 65006987814, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209177 := by decide +kernel

def plan : Schedule 19577300911 19580647736 64995343868 65006987814 :=
  .leaf slice bounds.1

end Direct300.S5583
