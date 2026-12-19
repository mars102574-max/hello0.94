import Direct300.Schedule

namespace Direct300.S7241

def slice : Slice := ⟨25093741614, 25097050862, 84301011981, 84312655931, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206828 := by decide +kernel

def plan : Schedule 25093741614 25097050862 84301011981 84312655931 :=
  .leaf slice bounds.1

end Direct300.S7241
