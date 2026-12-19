import Direct300.Schedule

namespace Direct300.S0024

def slice : Slice := ⟨108511808, 112916166, 270528772, 282224208, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 275273 := by decide +kernel

def plan : Schedule 108511808 112916166 270528772 282224208 :=
  .leaf slice bounds.1

end Direct300.S0024
