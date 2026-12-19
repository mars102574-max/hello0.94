import Direct300.Schedule

namespace Direct300.S7436

def slice : Slice := ⟨25738675151, 25741980604, 86571582117, 86583226063, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206591 := by decide +kernel

def plan : Schedule 25738675151 25741980604 86571582117 86583226063 :=
  .leaf slice bounds.1

end Direct300.S7436
