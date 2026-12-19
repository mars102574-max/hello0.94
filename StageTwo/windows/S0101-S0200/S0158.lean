import Direct300.Schedule

namespace Direct300.S0158

def slice : Slice := ⟨658096649, 662059281, 1829480420, 1841128934, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247665 := by decide +kernel

def plan : Schedule 658096649 662059281 1829480420 1841128934 :=
  .leaf slice bounds.1

end Direct300.S0158
