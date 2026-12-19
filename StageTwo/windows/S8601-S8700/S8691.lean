import Direct300.Schedule

namespace Direct300.S8691

def slice : Slice := ⟨29872775862, 29876059221, 101184738620, 101196382569, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205210 := by decide +kernel

def plan : Schedule 29872775862 29876059221 101184738620 101196382569 :=
  .leaf slice bounds.1

end Direct300.S8691
