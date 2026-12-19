import Direct300.Schedule

namespace Direct300.S4457

def slice : Slice := ⟨15790810884, 15794190942, 51884256835, 51895900787, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211254 := by decide +kernel

def plan : Schedule 15790810884 15794190942 51884256835 51895900787 :=
  .leaf slice bounds.1

end Direct300.S4457
