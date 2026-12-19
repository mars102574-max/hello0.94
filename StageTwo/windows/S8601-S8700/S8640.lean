import Direct300.Schedule

namespace Direct300.S8640

def slice : Slice := ⟨29705303028, 29708587216, 100590897199, 100602541149, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205262 := by decide +kernel

def plan : Schedule 29705303028 29708587216 100590897199 100602541149 :=
  .leaf slice bounds.1

end Direct300.S8640
