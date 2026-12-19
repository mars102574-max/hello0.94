import Direct300.Schedule

namespace Direct300.S7131

def slice : Slice := ⟨24729603186, 24732914623, 83020177546, 83031821496, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206965 := by decide +kernel

def plan : Schedule 24729603186 24732914623 83020177546 83031821496 :=
  .leaf slice bounds.1

end Direct300.S7131
