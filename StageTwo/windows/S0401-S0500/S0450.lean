import Direct300.Schedule

namespace Direct300.S0450

def slice : Slice := ⟨1780739044, 1784494069, 5232496835, 5244128805, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234690 := by decide +kernel

def plan : Schedule 1780739044 1784494069 5232496835 5244128805 :=
  .leaf slice bounds.1

end Direct300.S0450
