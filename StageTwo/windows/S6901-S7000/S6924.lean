import Direct300.Schedule

namespace Direct300.S6924

def slice : Slice := ⟨24043699054, 24047014712, 80609880020, 80621523969, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207229 := by decide +kernel

def plan : Schedule 24043699054 24047014712 80609880020 80621523969 :=
  .leaf slice bounds.1

end Direct300.S6924
