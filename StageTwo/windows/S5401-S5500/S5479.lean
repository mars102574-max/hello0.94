import Direct300.Schedule

namespace Direct300.S5479

def slice : Slice := ⟨19229087161, 19232436736, 63784373129, 63796017077, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209349 := by decide +kernel

def plan : Schedule 19229087161 19232436736 63784373129 63796017077 :=
  .leaf slice bounds.1

end Direct300.S5479
