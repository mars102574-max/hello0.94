import Direct300.Schedule

namespace Direct300.S7823

def slice : Slice := ⟨27016479616, 27019777850, 91077790535, 91089434483, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206140 := by decide +kernel

def plan : Schedule 27016479616 27019777850 91077790535 91089434483 :=
  .leaf slice bounds.1

end Direct300.S7823
