import Direct300.Schedule

namespace Direct300.S5998

def slice : Slice := ⟨20964043473, 20967379854, 69827582871, 69839226821, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208524 := by decide +kernel

def plan : Schedule 20964043473 20967379854 69827582871 69839226821 :=
  .leaf slice bounds.1

end Direct300.S5998
