import Direct300.Schedule

namespace Direct300.S2217

def slice : Slice := ⟨8113702875, 8117190515, 25799526877, 25811171885, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217978 := by decide +kernel

def plan : Schedule 8113702875 8117190515 25799526877 25811171885 :=
  .leaf slice bounds.1

end Direct300.S2217
