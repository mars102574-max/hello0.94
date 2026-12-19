import Direct300.Schedule

namespace Direct300.S6813

def slice : Slice := ⟨23675531454, 23678849432, 79317401637, 79329045586, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207374 := by decide +kernel

def plan : Schedule 23675531454 23678849432 79317401637 79329045586 :=
  .leaf slice bounds.1

end Direct300.S6813
