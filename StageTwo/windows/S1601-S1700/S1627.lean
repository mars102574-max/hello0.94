import Direct300.Schedule

namespace Direct300.S1627

def slice : Slice := ⟨6042133345, 6045670678, 18928971316, 18940616324, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221084 := by decide +kernel

def plan : Schedule 6042133345 6045670678 18928971316 18940616324 :=
  .leaf slice bounds.1

end Direct300.S1627
