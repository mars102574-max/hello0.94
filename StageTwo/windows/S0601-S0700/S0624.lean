import Direct300.Schedule

namespace Direct300.S0624

def slice : Slice := ⟨2428715904, 2432412052, 7256459550, 7268091520, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231010 := by decide +kernel

def plan : Schedule 2428715904 2432412052 7256459550 7268091520 :=
  .leaf slice bounds.1

end Direct300.S0624
