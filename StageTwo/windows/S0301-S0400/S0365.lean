import Direct300.Schedule

namespace Direct300.S0365

def slice : Slice := ⟨1459620495, 1463423460, 4242732442, 4254392708, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237686 := by decide +kernel

def plan : Schedule 1459620495 1463423460 4242732442 4254392708 :=
  .leaf slice bounds.1

end Direct300.S0365
