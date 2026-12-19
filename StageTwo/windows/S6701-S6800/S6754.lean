import Direct300.Schedule

namespace Direct300.S6754

def slice : Slice := ⟨23479733295, 23483052523, 78630408622, 78642052571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207452 := by decide +kernel

def plan : Schedule 23479733295 23483052523 78630408622 78642052571 :=
  .leaf slice bounds.1

end Direct300.S6754
