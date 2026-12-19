import Direct300.Schedule

namespace Direct300.S8443

def slice : Slice := ⟨29057997535, 29061284974, 98297039167, 98308683117, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205465 := by decide +kernel

def plan : Schedule 29057997535 29061284974 98297039167 98308683117 :=
  .leaf slice bounds.1

end Direct300.S8443
