import Direct300.Schedule

namespace Direct300.S5091

def slice : Slice := ⟨17927382387, 17930742745, 59266520759, 59278164707, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210023 := by decide +kernel

def plan : Schedule 17927382387 17930742745 59266520759 59278164707 :=
  .leaf slice bounds.1

end Direct300.S5091
