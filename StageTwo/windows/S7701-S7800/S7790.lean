import Direct300.Schedule

namespace Direct300.S7790

def slice : Slice := ⟨26907627687, 26910926522, 90693540205, 90705184155, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206178 := by decide +kernel

def plan : Schedule 26907627687 26910926522 90693540205 90705184155 :=
  .leaf slice bounds.1

end Direct300.S7790
