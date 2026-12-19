import Direct300.Schedule

namespace Direct300.S8406

def slice : Slice := ⟨28936350534, 28939638593, 97866213037, 97877856989, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205504 := by decide +kernel

def plan : Schedule 28936350534 28939638593 97866213037 97877856989 :=
  .leaf slice bounds.1

end Direct300.S8406
