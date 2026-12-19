import Direct300.Schedule

namespace Direct300.S6152

def slice : Slice := ⟨21477563540, 21480896243, 71620751079, 71632395027, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208294 := by decide +kernel

def plan : Schedule 21477563540 21480896243 71620751079 71632395027 :=
  .leaf slice bounds.1

end Direct300.S6152
