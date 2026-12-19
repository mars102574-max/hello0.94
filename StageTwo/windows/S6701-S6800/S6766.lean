import Direct300.Schedule

namespace Direct300.S6766

def slice : Slice := ⟨23519562630, 23522881603, 78770136015, 78781779965, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207436 := by decide +kernel

def plan : Schedule 23519562630 23522881603 78770136015 78781779965 :=
  .leaf slice bounds.1

end Direct300.S6766
