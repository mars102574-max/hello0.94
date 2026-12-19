import Direct300.Schedule

namespace Direct300.S6360

def slice : Slice := ⟨22170264854, 22173592746, 74042692554, 74054336504, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207994 := by decide +kernel

def plan : Schedule 22170264854 22173592746 74042692554 74054336504 :=
  .leaf slice bounds.1

end Direct300.S6360
