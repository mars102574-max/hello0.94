import Direct300.Schedule

namespace Direct300.S4120

def slice : Slice := ⟨14649696063, 14653088182, 47959979821, 47971624830, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212008 := by decide +kernel

def plan : Schedule 14649696063 14653088182 47959979821 47971624830 :=
  .leaf slice bounds.1

end Direct300.S4120
