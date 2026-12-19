import Direct300.Schedule

namespace Direct300.S8523

def slice : Slice := ⟨29320940008, 29324226116, 99228555121, 99240199067, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205382 := by decide +kernel

def plan : Schedule 29320940008 29324226116 99228555121 99240199067 :=
  .leaf slice bounds.1

end Direct300.S8523
