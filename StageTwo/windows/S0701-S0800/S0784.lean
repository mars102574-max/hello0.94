import Direct300.Schedule

namespace Direct300.S0784

def slice : Slice := ⟨3016781489, 3020437574, 9117574689, 9129206659, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228506 := by decide +kernel

def plan : Schedule 3016781489 3020437574 9117574689 9129206659 :=
  .leaf slice bounds.1

end Direct300.S0784
