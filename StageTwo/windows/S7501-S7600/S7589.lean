import Direct300.Schedule

namespace Direct300.S7589

def slice : Slice := ⟨26244188238, 26247490790, 88353106372, 88364750321, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206410 := by decide +kernel

def plan : Schedule 26244188238 26247490790 88353106372 88364750321 :=
  .leaf slice bounds.1

end Direct300.S7589
