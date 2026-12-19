import Direct300.Schedule

namespace Direct300.S0637

def slice : Slice := ⟨2476743812, 2480436306, 7407675154, 7419307124, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230781 := by decide +kernel

def plan : Schedule 2476743812 2480436306 7407675154 7419307124 :=
  .leaf slice bounds.1

end Direct300.S0637
