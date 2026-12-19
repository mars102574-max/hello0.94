import Direct300.Schedule

namespace Direct300.S6238

def slice : Slice := ⟨21764090379, 21767421072, 72622130728, 72633774677, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208169 := by decide +kernel

def plan : Schedule 21764090379 21767421072 72622130728 72633774677 :=
  .leaf slice bounds.1

end Direct300.S6238
