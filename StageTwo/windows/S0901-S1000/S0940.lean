import Direct300.Schedule

namespace Direct300.S0940

def slice : Slice := ⟨3584628087, 3588252918, 10932161948, 10943793920, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226552 := by decide +kernel

def plan : Schedule 3584628087 3588252918 10932161948 10943793920 :=
  .leaf slice bounds.1

end Direct300.S0940
