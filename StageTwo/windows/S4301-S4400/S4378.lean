import Direct300.Schedule

namespace Direct300.S4378

def slice : Slice := ⟨15523680022, 15527062746, 50964384833, 50976028783, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211421 := by decide +kernel

def plan : Schedule 15523680022 15527062746 50964384833 50976028783 :=
  .leaf slice bounds.1

end Direct300.S4378
