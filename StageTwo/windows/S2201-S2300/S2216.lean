import Direct300.Schedule

namespace Direct300.S2216

def slice : Slice := ⟨8110215164, 8113702875, 25787881869, 25799526877, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217982 := by decide +kernel

def plan : Schedule 8110215164 8113702875 25787881869 25799526877 :=
  .leaf slice bounds.1

end Direct300.S2216
