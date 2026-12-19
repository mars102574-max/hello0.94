import Direct300.Schedule

namespace Direct300.S6698

def slice : Slice := ⟨23293822436, 23297142861, 77978347455, 77989991402, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207527 := by decide +kernel

def plan : Schedule 23293822436 23297142861 77978347455 77989991402 :=
  .leaf slice bounds.1

end Direct300.S6698
