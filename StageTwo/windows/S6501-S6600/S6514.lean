import Direct300.Schedule

namespace Direct300.S6514

def slice : Slice := ⟨22682494827, 22685819265, 75835860762, 75847504711, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207778 := by decide +kernel

def plan : Schedule 22682494827 22685819265 75835860762 75847504711 :=
  .leaf slice bounds.1

end Direct300.S6514
