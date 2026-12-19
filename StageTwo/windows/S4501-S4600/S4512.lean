import Direct300.Schedule

namespace Direct300.S4512

def slice : Slice := ⟨15976664643, 15980042874, 52524674054, 52536318000, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211140 := by decide +kernel

def plan : Schedule 15976664643 15980042874 52524674054 52536318000 :=
  .leaf slice bounds.1

end Direct300.S4512
