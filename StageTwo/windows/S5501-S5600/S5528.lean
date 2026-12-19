import Direct300.Schedule

namespace Direct300.S5528

def slice : Slice := ⟨19393185046, 19396533318, 64354926651, 64366570598, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209267 := by decide +kernel

def plan : Schedule 19393185046 19396533318 64354926651 64366570598 :=
  .leaf slice bounds.1

end Direct300.S5528
