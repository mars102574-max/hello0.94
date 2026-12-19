import Direct300.Schedule

namespace Direct300.S6834

def slice : Slice := ⟨23745204574, 23748522110, 79561924575, 79573568523, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207346 := by decide +kernel

def plan : Schedule 23745204574 23748522110 79561924575 79573568523 :=
  .leaf slice bounds.1

end Direct300.S6834
