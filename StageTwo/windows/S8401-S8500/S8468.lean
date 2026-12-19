import Direct300.Schedule

namespace Direct300.S8468

def slice : Slice := ⟨29140178496, 29143465518, 98588137902, 98599781853, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205439 := by decide +kernel

def plan : Schedule 29140178496 29143465518 98588137902 98599781853 :=
  .leaf slice bounds.1

end Direct300.S8468
