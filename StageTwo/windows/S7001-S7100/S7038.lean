import Direct300.Schedule

namespace Direct300.S7038

def slice : Slice := ⟨24421551398, 24424864715, 81937290251, 81948934200, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207083 := by decide +kernel

def plan : Schedule 24421551398 24424864715 81937290251 81948934200 :=
  .leaf slice bounds.1

end Direct300.S7038
