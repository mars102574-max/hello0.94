import Direct300.Schedule

namespace Direct300.S6548

def slice : Slice := ⟨22795513323, 22798837010, 76231755043, 76243398992, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207731 := by decide +kernel

def plan : Schedule 22795513323 22798837010 76231755043 76243398992 :=
  .leaf slice bounds.1

end Direct300.S6548
