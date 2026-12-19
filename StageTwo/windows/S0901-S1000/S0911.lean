import Direct300.Schedule

namespace Direct300.S0911

def slice : Slice := ⟨3479428046, 3483058237, 10594834830, 10606466801, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226887 := by decide +kernel

def plan : Schedule 3479428046 3483058237 10594834830 10606466801 :=
  .leaf slice bounds.1

end Direct300.S0911
