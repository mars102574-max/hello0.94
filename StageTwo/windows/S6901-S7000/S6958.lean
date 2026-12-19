import Direct300.Schedule

namespace Direct300.S6958

def slice : Slice := ⟨24156419825, 24159734780, 81005774301, 81017418248, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207185 := by decide +kernel

def plan : Schedule 24156419825 24159734780 81005774301 81017418248 :=
  .leaf slice bounds.1

end Direct300.S6958
