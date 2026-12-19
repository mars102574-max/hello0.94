import Direct300.Schedule

namespace Direct300.S0724

def slice : Slice := ⟨2796999125, 2800669088, 8419656513, 8431288481, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229373 := by decide +kernel

def plan : Schedule 2796999125 2800669088 8419656513 8431288481 :=
  .leaf slice bounds.1

end Direct300.S0724
