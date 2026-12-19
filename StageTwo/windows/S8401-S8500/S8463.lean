import Direct300.Schedule

namespace Direct300.S8463

def slice : Slice := ⟨29123743138, 29127030243, 98529918156, 98541562104, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205445 := by decide +kernel

def plan : Schedule 29123743138 29127030243 98529918156 98541562104 :=
  .leaf slice bounds.1

end Direct300.S8463
