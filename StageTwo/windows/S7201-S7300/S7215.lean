import Direct300.Schedule

namespace Direct300.S7215

def slice : Slice := ⟨25007694235, 25011003997, 83998269298, 84009913248, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206861 := by decide +kernel

def plan : Schedule 25007694235 25011003997 83998269298 84009913248 :=
  .leaf slice bounds.1

end Direct300.S7215
