import Direct300.Schedule

namespace Direct300.S0063

def slice : Slice := ⟨274609428, 278698504, 725203768, 736658045, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 255568 := by decide +kernel

def plan : Schedule 274609428 278698504 725203768 736658045 :=
  .leaf slice bounds.1

end Direct300.S0063
