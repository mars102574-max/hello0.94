import Direct300.Schedule

namespace Direct300.S1628

def slice : Slice := ⟨6045670678, 6049207911, 18940616324, 18952261334, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221078 := by decide +kernel

def plan : Schedule 6045670678 6049207911 18940616324 18952261334 :=
  .leaf slice bounds.1

end Direct300.S1628
