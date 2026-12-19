import Direct300.Schedule

namespace Direct300.S0394

def slice : Slice := ⟨1569703659, 1573492344, 4580880164, 4592540433, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 236793 := by decide +kernel

def plan : Schedule 1569703659 1573492344 4580880164 4592540433 :=
  .leaf slice bounds.1

end Direct300.S0394
