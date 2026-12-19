import Direct300.Schedule

namespace Direct300.S0909

def slice : Slice := ⟨3472167100, 3475797667, 10571570890, 10583202859, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226911 := by decide +kernel

def plan : Schedule 3472167100 3475797667 10571570890 10583202859 :=
  .leaf slice bounds.1

end Direct300.S0909
