import Direct300.Schedule

namespace Direct300.S0667

def slice : Slice := ⟨2587399723, 2591084087, 7756634242, 7768266212, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230273 := by decide +kernel

def plan : Schedule 2587399723 2591084087 7756634242 7768266212 :=
  .leaf slice bounds.1

end Direct300.S0667
