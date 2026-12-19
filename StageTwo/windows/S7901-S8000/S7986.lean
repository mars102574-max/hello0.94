import Direct300.Schedule

namespace Direct300.S7986

def slice : Slice := ⟨27553853926, 27557149234, 92975754290, 92987398238, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205957 := by decide +kernel

def plan : Schedule 27553853926 27557149234 92975754290 92987398238 :=
  .leaf slice bounds.1

end Direct300.S7986
