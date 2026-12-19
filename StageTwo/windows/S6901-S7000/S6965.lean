import Direct300.Schedule

namespace Direct300.S6965

def slice : Slice := ⟨24179624080, 24182938891, 81087281945, 81098925894, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207176 := by decide +kernel

def plan : Schedule 24179624080 24182938891 81087281945 81098925894 :=
  .leaf slice bounds.1

end Direct300.S6965
