import Direct300.Schedule

namespace Direct300.S7742

def slice : Slice := ⟨26749262133, 26752561846, 90134630633, 90146274582, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206233 := by decide +kernel

def plan : Schedule 26749262133 26752561846 90134630633 90146274582 :=
  .leaf slice bounds.1

end Direct300.S7742
