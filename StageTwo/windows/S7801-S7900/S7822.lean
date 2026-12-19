import Direct300.Schedule

namespace Direct300.S7822

def slice : Slice := ⟨27013181364, 27016479616, 91066146587, 91077790535, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206141 := by decide +kernel

def plan : Schedule 27013181364 27016479616 91066146587 91077790535 :=
  .leaf slice bounds.1

end Direct300.S7822
