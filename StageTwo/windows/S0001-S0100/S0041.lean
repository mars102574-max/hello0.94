import Direct300.Schedule

namespace Direct300.S0041

def slice : Slice := ⟨182230574, 186504290, 469351159, 481046594, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 267108 := by decide +kernel

def plan : Schedule 182230574 186504290 469351159 481046594 :=
  .leaf slice bounds.1

end Direct300.S0041
