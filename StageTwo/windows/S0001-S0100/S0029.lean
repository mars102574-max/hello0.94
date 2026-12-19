import Direct300.Schedule

namespace Direct300.S0029

def slice : Slice := ⟨130435303, 134792519, 329005945, 340701378, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 272326 := by decide +kernel

def plan : Schedule 130435303 134792519 329005945 340701378 :=
  .leaf slice bounds.1

end Direct300.S0029
