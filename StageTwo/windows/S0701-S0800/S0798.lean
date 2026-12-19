import Direct300.Schedule

namespace Direct300.S0798

def slice : Slice := ⟨3067946649, 3071599663, 9280422262, 9292054232, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228314 := by decide +kernel

def plan : Schedule 3067946649 3071599663 9280422262 9292054232 :=
  .leaf slice bounds.1

end Direct300.S0798
