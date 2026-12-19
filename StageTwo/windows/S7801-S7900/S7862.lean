import Direct300.Schedule

namespace Direct300.S7862

def slice : Slice := ⟨27145097325, 27148394854, 91531904561, 91543548513, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206096 := by decide +kernel

def plan : Schedule 27145097325 27148394854 91531904561 91543548513 :=
  .leaf slice bounds.1

end Direct300.S7862
