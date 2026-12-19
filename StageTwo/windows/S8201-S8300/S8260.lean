import Direct300.Schedule

namespace Direct300.S8260

def slice : Slice := ⟨28456112661, 28459403195, 96166196425, 96177840377, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205659 := by decide +kernel

def plan : Schedule 28456112661 28459403195 96166196425 96177840377 :=
  .leaf slice bounds.1

end Direct300.S8260
