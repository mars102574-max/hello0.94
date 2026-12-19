import Direct300.Schedule

namespace Direct300.S0668

def slice : Slice := ⟨2591084087, 2594768187, 7768266212, 7779898182, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230257 := by decide +kernel

def plan : Schedule 2591084087 2594768187 7768266212 7779898182 :=
  .leaf slice bounds.1

end Direct300.S0668
