import Direct300.Schedule

namespace Direct300.S2485

def slice : Slice := ⟨9045939684, 9049409341, 28920389405, 28932034416, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216854 := by decide +kernel

def plan : Schedule 9045939684 9049409341 28920389405 28932034416 :=
  .leaf slice bounds.1

end Direct300.S2485
