import Direct300.Schedule

namespace Direct300.S4920

def slice : Slice := ⟨17352330395, 17355695793, 57275405409, 57287049360, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210338 := by decide +kernel

def plan : Schedule 17352330395 17355695793 57275405409 57287049360 :=
  .leaf slice bounds.1

end Direct300.S4920
