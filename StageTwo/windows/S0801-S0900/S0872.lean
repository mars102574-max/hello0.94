import Direct300.Schedule

namespace Direct300.S0872

def slice : Slice := ⟨3337701587, 3341339287, 10141188016, 10152819985, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227357 := by decide +kernel

def plan : Schedule 3337701587 3341339287 10141188016 10152819985 :=
  .leaf slice bounds.1

end Direct300.S0872
