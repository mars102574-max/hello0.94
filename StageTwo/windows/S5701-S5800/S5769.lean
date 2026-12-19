import Direct300.Schedule

namespace Direct300.S5769

def slice : Slice := ⟨20199365536, 20202707580, 67161118455, 67172762405, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208878 := by decide +kernel

def plan : Schedule 20199365536 20202707580 67161118455 67172762405 :=
  .leaf slice bounds.1

end Direct300.S5769
