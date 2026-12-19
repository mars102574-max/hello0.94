import Direct300.Schedule

namespace Direct300.S5036

def slice : Slice := ⟨17742517946, 17745879905, 58626103543, 58637747493, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210123 := by decide +kernel

def plan : Schedule 17742517946 17745879905 58626103543 58637747493 :=
  .leaf slice bounds.1

end Direct300.S5036
