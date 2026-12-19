import Direct300.Schedule

namespace Direct300.S0396

def slice : Slice := ⟨1577280556, 1581068299, 4604200696, 4615860964, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 236734 := by decide +kernel

def plan : Schedule 1577280556 1581068299 4604200696 4615860964 :=
  .leaf slice bounds.1

end Direct300.S0396
