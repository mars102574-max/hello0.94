import Direct300.Schedule

namespace Direct300.S0767

def slice : Slice := ⟨2954593869, 2958253765, 8919831207, 8931463175, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228744 := by decide +kernel

def plan : Schedule 2954593869 2958253765 8919831207 8931463175 :=
  .leaf slice bounds.1

end Direct300.S0767
