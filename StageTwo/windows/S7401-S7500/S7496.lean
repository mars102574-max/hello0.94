import Direct300.Schedule

namespace Direct300.S7496

def slice : Slice := ⟨25936968540, 25940272848, 87270219081, 87281863030, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206520 := by decide +kernel

def plan : Schedule 25936968540 25940272848 87270219081 87281863030 :=
  .leaf slice bounds.1

end Direct300.S7496
