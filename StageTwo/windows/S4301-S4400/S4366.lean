import Direct300.Schedule

namespace Direct300.S4366

def slice : Slice := ⟨15483083135, 15486466577, 50824652138, 50836297151, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 211466 := by decide +kernel

def plan : Schedule 15483083135 15486466577 50824652138 50836297151 :=
  .leaf slice bounds.1

end Direct300.S4366
