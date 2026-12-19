import Direct300.Schedule

namespace Direct300.S0553

def slice : Slice := ⟨2165530574, 2169248268, 6430589707, 6442221677, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232356 := by decide +kernel

def plan : Schedule 2165530574 2169248268 6430589707 6442221677 :=
  .leaf slice bounds.1

end Direct300.S0553
