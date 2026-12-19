import Direct300.Schedule

namespace Direct300.S9220

def slice : Slice := ⟨31607459283, 31610734346, 107344387854, 107356031805, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204692 := by decide +kernel

def plan : Schedule 31607459283 31610734346 107344387854 107356031805 :=
  .leaf slice bounds.1

end Direct300.S9220
