import Direct300.Schedule

namespace Direct300.S7037

def slice : Slice := ⟨24418238061, 24421551398, 81925646301, 81937290251, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207084 := by decide +kernel

def plan : Schedule 24418238061 24421551398 81925646301 81937290251 :=
  .leaf slice bounds.1

end Direct300.S7037
