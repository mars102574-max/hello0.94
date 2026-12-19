import Direct300.Schedule

namespace Direct300.S8333

def slice : Slice := ⟨28696276765, 28699566055, 97016204731, 97027848680, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205581 := by decide +kernel

def plan : Schedule 28696276765 28699566055 97016204731 97027848680 :=
  .leaf slice bounds.1

end Direct300.S8333
