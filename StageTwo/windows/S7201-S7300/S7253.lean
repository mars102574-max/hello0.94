import Direct300.Schedule

namespace Direct300.S7253

def slice : Slice := ⟨25133451285, 25136760296, 84440739373, 84452383323, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206814 := by decide +kernel

def plan : Schedule 25133451285 25136760296 84440739373 84452383323 :=
  .leaf slice bounds.1

end Direct300.S7253
