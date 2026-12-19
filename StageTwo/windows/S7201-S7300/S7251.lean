import Direct300.Schedule

namespace Direct300.S7251

def slice : Slice := ⟨25126833204, 25130142254, 84417451476, 84429095423, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206816 := by decide +kernel

def plan : Schedule 25126833204 25130142254 84417451476 84429095423 :=
  .leaf slice bounds.1

end Direct300.S7251
