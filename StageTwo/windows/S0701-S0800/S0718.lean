import Direct300.Schedule

namespace Direct300.S0718

def slice : Slice := ⟨2774974254, 2778645674, 8349864695, 8361496666, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229464 := by decide +kernel

def plan : Schedule 2774974254 2778645674 8349864695 8361496666 :=
  .leaf slice bounds.1

end Direct300.S0718
