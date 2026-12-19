import Direct300.Schedule

namespace Direct300.S6916

def slice : Slice := ⟨24017173043, 24020488867, 80516728424, 80528372374, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207239 := by decide +kernel

def plan : Schedule 24017173043 24020488867 80516728424 80528372374 :=
  .leaf slice bounds.1

end Direct300.S6916
