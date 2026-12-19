import Direct300.Schedule

namespace Direct300.S9282

def slice : Slice := ⟨31810484544, 31813758669, 108066312717, 108077956668, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204633 := by decide +kernel

def plan : Schedule 31810484544 31813758669 108066312717 108077956668 :=
  .leaf slice bounds.1

end Direct300.S9282
