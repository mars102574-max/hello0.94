import Direct300.Schedule

namespace Direct300.S7917

def slice : Slice := ⟨27326434636, 27329731175, 92172321778, 92183965729, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206034 := by decide +kernel

def plan : Schedule 27326434636 27329731175 92172321778 92183965729 :=
  .leaf slice bounds.1

end Direct300.S7917
