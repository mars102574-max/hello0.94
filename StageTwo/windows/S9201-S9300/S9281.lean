import Direct300.Schedule

namespace Direct300.S9281

def slice : Slice := ⟨31807210404, 31810484544, 108054668768, 108066312717, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204634 := by decide +kernel

def plan : Schedule 31807210404 31810484544 108054668768 108066312717 :=
  .leaf slice bounds.1

end Direct300.S9281
