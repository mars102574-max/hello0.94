import Direct300.Schedule

namespace Direct300.S5144

def slice : Slice := ⟨18105441670, 18108800504, 59883650077, 59895294027, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209928 := by decide +kernel

def plan : Schedule 18105441670 18108800504 59883650077 59895294027 :=
  .leaf slice bounds.1

end Direct300.S5144
