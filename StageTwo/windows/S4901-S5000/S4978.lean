import Direct300.Schedule

namespace Direct300.S4978

def slice : Slice := ⟨17547474035, 17550837702, 57950754478, 57962398426, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210230 := by decide +kernel

def plan : Schedule 17547474035 17550837702 57950754478 57962398426 :=
  .leaf slice bounds.1

end Direct300.S4978
