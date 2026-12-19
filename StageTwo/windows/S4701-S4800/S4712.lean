import Direct300.Schedule

namespace Direct300.S4712

def slice : Slice := ⟨16651664935, 16655036724, 54853463935, 54865107883, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210737 := by decide +kernel

def plan : Schedule 16651664935 16655036724 54853463935 54865107883 :=
  .leaf slice bounds.1

end Direct300.S4712
