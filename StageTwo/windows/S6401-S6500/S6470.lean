import Direct300.Schedule

namespace Direct300.S6470

def slice : Slice := ⟨22536197583, 22539522999, 75323526988, 75335170938, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207839 := by decide +kernel

def plan : Schedule 22536197583 22539522999 75323526988 75335170938 :=
  .leaf slice bounds.1

end Direct300.S6470
