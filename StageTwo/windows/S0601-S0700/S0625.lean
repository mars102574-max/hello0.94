import Direct300.Schedule

namespace Direct300.S0625

def slice : Slice := ⟨2432412052, 2436107916, 7268091520, 7279723490, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230992 := by decide +kernel

def plan : Schedule 2432412052 2436107916 7268091520 7279723490 :=
  .leaf slice bounds.1

end Direct300.S0625
