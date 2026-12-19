import Direct300.Schedule

namespace Direct300.S0148

def slice : Slice := ⟨618397699, 622373681, 1712995284, 1724643798, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 248499 := by decide +kernel

def plan : Schedule 618397699 622373681 1712995284 1724643798 :=
  .leaf slice bounds.1

end Direct300.S0148
