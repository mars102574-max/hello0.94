import Direct300.Schedule

namespace Direct300.S0236

def slice : Slice := ⟨964036993, 967923497, 2738558093, 2750218360, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 242907 := by decide +kernel

def plan : Schedule 964036993 967923497 2738558093 2750218360 :=
  .leaf slice bounds.1

end Direct300.S0236
