import Direct300.Schedule

namespace Direct300.S0575

def slice : Slice := ⟨2247245953, 2250956661, 6686493040, 6698125007, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 231920 := by decide +kernel

def plan : Schedule 2247245953 2250956661 6686493040 6698125007 :=
  .leaf slice bounds.1

end Direct300.S0575
