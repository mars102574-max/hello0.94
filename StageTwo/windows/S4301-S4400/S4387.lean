import Direct300.Schedule

namespace Direct300.S4387

def slice : Slice := ⟨15554123310, 15557505728, 51069180377, 51080824327, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211402 := by decide +kernel

def plan : Schedule 15554123310 15557505728 51069180377 51080824327 :=
  .leaf slice bounds.1

end Direct300.S4387
