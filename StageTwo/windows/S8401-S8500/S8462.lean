import Direct300.Schedule

namespace Direct300.S8462

def slice : Slice := ⟨29120456016, 29123743138, 98518274205, 98529918156, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205446 := by decide +kernel

def plan : Schedule 29120456016 29123743138 98518274205 98529918156 :=
  .leaf slice bounds.1

end Direct300.S8462
