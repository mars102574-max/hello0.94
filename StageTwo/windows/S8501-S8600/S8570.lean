import Direct300.Schedule

namespace Direct300.S8570

def slice : Slice := ⟨29475369271, 29478654604, 99775820743, 99787464689, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205334 := by decide +kernel

def plan : Schedule 29475369271 29478654604 99775820743 99787464689 :=
  .leaf slice bounds.1

end Direct300.S8570
