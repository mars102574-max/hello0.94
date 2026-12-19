import Direct300.Schedule

namespace Direct300.S0600

def slice : Slice := ⟨2339921838, 2343624955, 6977292280, 6988924248, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231445 := by decide +kernel

def plan : Schedule 2339921838 2343624955 6977292280 6988924248 :=
  .leaf slice bounds.1

end Direct300.S0600
