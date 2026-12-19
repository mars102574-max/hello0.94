import Direct300.Schedule

namespace Direct300.S1625

def slice : Slice := ⟨6035058378, 6038595911, 18905681297, 18917326305, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221096 := by decide +kernel

def plan : Schedule 6035058378 6038595911 18905681297 18917326305 :=
  .leaf slice bounds.1

end Direct300.S1625
