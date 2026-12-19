import Direct300.Schedule

namespace Direct300.S0038

def slice : Slice := ⟨169373707, 173665452, 434264857, 445960288, 11695431⟩

theorem bounds : slice.Valid ∧ slice.pages = 268235 := by decide +kernel

def plan : Schedule 169373707 173665452 434264857 445960288 :=
  .leaf slice bounds.1

end Direct300.S0038
