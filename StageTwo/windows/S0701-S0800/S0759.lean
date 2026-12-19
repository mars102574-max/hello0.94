import Direct300.Schedule

namespace Direct300.S0759

def slice : Slice := ⟨2925306497, 2928968219, 8826775448, 8838407418, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228858 := by decide +kernel

def plan : Schedule 2925306497 2928968219 8826775448 8838407418 :=
  .leaf slice bounds.1

end Direct300.S0759
