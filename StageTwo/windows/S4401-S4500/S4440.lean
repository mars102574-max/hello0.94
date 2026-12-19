import Direct300.Schedule

namespace Direct300.S4440

def slice : Slice := ⟨15733344782, 15736725409, 51686309695, 51697953645, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211290 := by decide +kernel

def plan : Schedule 15733344782 15736725409 51686309695 51697953645 :=
  .leaf slice bounds.1

end Direct300.S4440
