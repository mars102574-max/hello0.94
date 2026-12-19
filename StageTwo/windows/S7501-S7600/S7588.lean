import Direct300.Schedule

namespace Direct300.S7588

def slice : Slice := ⟨26240885668, 26244188238, 88341462426, 88353106372, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206411 := by decide +kernel

def plan : Schedule 26240885668 26244188238 88341462426 88353106372 :=
  .leaf slice bounds.1

end Direct300.S7588
