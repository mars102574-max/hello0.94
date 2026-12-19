import Direct300.Schedule

namespace Direct300.S4530

def slice : Slice := ⟨16037467774, 16040845413, 52734265143, 52745909092, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211103 := by decide +kernel

def plan : Schedule 16037467774 16040845413 52734265143 52745909092 :=
  .leaf slice bounds.1

end Direct300.S4530
