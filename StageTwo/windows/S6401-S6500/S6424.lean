import Direct300.Schedule

namespace Direct300.S6424

def slice : Slice := ⟨22383204290, 22386530735, 74787905318, 74799549265, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207903 := by decide +kernel

def plan : Schedule 22383204290 22386530735 74787905318 74799549265 :=
  .leaf slice bounds.1

end Direct300.S6424
