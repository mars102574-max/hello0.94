import Direct300.Schedule

namespace Direct300.S7783

def slice : Slice := ⟨26884535334, 26887834297, 90612032559, 90623676510, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206186 := by decide +kernel

def plan : Schedule 26884535334 26887834297 90612032559 90623676510 :=
  .leaf slice bounds.1

end Direct300.S7783
