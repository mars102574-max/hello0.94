import Direct300.Schedule

namespace Direct300.S0037

def slice : Slice := ⟨165075594, 169373707, 422569419, 434264857, 11695438⟩

theorem bounds : slice.Valid ∧ slice.pages = 268633 := by decide +kernel

def plan : Schedule 165075594 169373707 422569419 434264857 :=
  .leaf slice bounds.1

end Direct300.S0037
