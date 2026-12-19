import Direct300.Schedule

namespace Direct300.S4845

def slice : Slice := ⟨17099839542, 17103207210, 56402109204, 56413753154, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210480 := by decide +kernel

def plan : Schedule 17099839542 17103207210 56402109204 56413753154 :=
  .leaf slice bounds.1

end Direct300.S4845
