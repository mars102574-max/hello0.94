import Direct300.Schedule

namespace Direct300.S1626

def slice : Slice := ⟨6038595911, 6042133345, 18917326305, 18928971316, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221090 := by decide +kernel

def plan : Schedule 6038595911 6042133345 18917326305 18928971316 :=
  .leaf slice bounds.1

end Direct300.S1626
