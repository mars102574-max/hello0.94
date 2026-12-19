import Direct300.Schedule

namespace Direct300.S4699

def slice : Slice := ⟨16607828804, 16611201003, 54702092594, 54713736542, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210763 := by decide +kernel

def plan : Schedule 16607828804 16611201003 54702092594 54713736542 :=
  .leaf slice bounds.1

end Direct300.S4699
