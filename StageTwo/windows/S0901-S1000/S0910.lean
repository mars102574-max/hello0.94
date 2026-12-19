import Direct300.Schedule

namespace Direct300.S0910

def slice : Slice := ⟨3475797667, 3479428046, 10583202859, 10594834830, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226899 := by decide +kernel

def plan : Schedule 3475797667 3479428046 10583202859 10594834830 :=
  .leaf slice bounds.1

end Direct300.S0910
