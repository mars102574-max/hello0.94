import Direct300.Schedule

namespace Direct300.S5571

def slice : Slice := ⟨19537136959, 19540484099, 64855616474, 64867260423, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209197 := by decide +kernel

def plan : Schedule 19537136959 19540484099 64855616474 64867260423 :=
  .leaf slice bounds.1

end Direct300.S5571
