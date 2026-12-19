import Direct300.Schedule

namespace Direct300.S0596

def slice : Slice := ⟨2325106394, 2328810702, 6930764400, 6942396370, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231520 := by decide +kernel

def plan : Schedule 2325106394 2328810702 6930764400 6942396370 :=
  .leaf slice bounds.1

end Direct300.S0596
