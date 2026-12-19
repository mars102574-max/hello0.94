import Direct300.Schedule

namespace Direct300.S5767

def slice : Slice := ⟨20192681373, 20196023467, 67137830559, 67149474506, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208881 := by decide +kernel

def plan : Schedule 20192681373 20196023467 67137830559 67149474506 :=
  .leaf slice bounds.1

end Direct300.S5767
