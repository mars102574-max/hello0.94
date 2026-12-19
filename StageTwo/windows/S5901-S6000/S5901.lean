import Direct300.Schedule

namespace Direct300.S5901

def slice : Slice := ⟨20640298731, 20643637481, 68698119780, 68709763726, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208672 := by decide +kernel

def plan : Schedule 20640298731 20643637481 68698119780 68709763726 :=
  .leaf slice bounds.1

end Direct300.S5901
