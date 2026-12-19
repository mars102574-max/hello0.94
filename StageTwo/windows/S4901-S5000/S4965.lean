import Direct300.Schedule

namespace Direct300.S4965

def slice : Slice := ⟨17503743659, 17507107712, 57799383134, 57811027081, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210254 := by decide +kernel

def plan : Schedule 17503743659 17507107712 57799383134 57811027081 :=
  .leaf slice bounds.1

end Direct300.S4965
