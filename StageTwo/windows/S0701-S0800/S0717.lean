import Direct300.Schedule

namespace Direct300.S0717

def slice : Slice := ⟨2771302590, 2774974254, 8338232724, 8349864695, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229479 := by decide +kernel

def plan : Schedule 2771302590 2774974254 8338232724 8349864695 :=
  .leaf slice bounds.1

end Direct300.S0717
