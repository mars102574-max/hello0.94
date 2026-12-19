import Direct300.Schedule

namespace Direct300.S6427

def slice : Slice := ⟨22393183559, 22396509937, 74822837164, 74834481113, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207899 := by decide +kernel

def plan : Schedule 22393183559 22396509937 74822837164 74834481113 :=
  .leaf slice bounds.1

end Direct300.S6427
