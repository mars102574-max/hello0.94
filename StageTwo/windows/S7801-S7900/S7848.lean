import Direct300.Schedule

namespace Direct300.S7848

def slice : Slice := ⟨27098930033, 27102227814, 91368889271, 91380533219, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206112 := by decide +kernel

def plan : Schedule 27098930033 27102227814 91368889271 91380533219 :=
  .leaf slice bounds.1

end Direct300.S7848
