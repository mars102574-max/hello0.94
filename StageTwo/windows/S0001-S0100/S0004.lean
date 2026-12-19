import Direct300.Schedule

namespace Direct300.S0004

def slice : Slice := ⟨16000000, 21547278, 35014654, 48175189, 13160535⟩

theorem bounds : slice.Valid ∧ slice.pages = 346705 := by decide +kernel

def plan : Schedule 16000000 21547278 35014654 48175189 :=
  .leaf slice bounds.1

end Direct300.S0004
