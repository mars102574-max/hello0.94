import Direct300.Schedule

namespace Direct300.S5986

def slice : Slice := ⟨20924005008, 20927341680, 69687855478, 69699499426, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208542 := by decide +kernel

def plan : Schedule 20924005008 20927341680 69687855478 69699499426 :=
  .leaf slice bounds.1

end Direct300.S5986
