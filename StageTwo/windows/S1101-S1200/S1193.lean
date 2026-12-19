import Direct300.Schedule

namespace Direct300.S1193

def slice : Slice := ⟨4496415441, 4500000000, 13875050262, 13886682231, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224035 := by decide +kernel

def plan : Schedule 4496415441 4500000000 13875050262 13886682231 :=
  .leaf slice bounds.1

end Direct300.S1193
