import Direct300.Schedule

namespace Direct300.S7912

def slice : Slice := ⟨27309951672, 27313248301, 92114102031, 92125745982, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206040 := by decide +kernel

def plan : Schedule 27309951672 27313248301 92114102031 92125745982 :=
  .leaf slice bounds.1

end Direct300.S7912
