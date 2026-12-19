import Direct300.Schedule

namespace Direct300.S0060

def slice : Slice := ⟨262321168, 266420822, 690840939, 702295215, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 256229 := by decide +kernel

def plan : Schedule 262321168 266420822 690840939 702295215 :=
  .leaf slice bounds.1

end Direct300.S0060
