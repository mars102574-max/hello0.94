import Direct300.Schedule

namespace Direct300.S5078

def slice : Slice := ⟨17883695092, 17887055827, 59115149417, 59126793367, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210046 := by decide +kernel

def plan : Schedule 17883695092 17887055827 59115149417 59126793367 :=
  .leaf slice bounds.1

end Direct300.S5078
