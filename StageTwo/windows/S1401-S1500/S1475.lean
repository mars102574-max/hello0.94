import Direct300.Schedule

namespace Direct300.S1475

def slice : Slice := ⟨5503253131, 5506806507, 17158929882, 17170574890, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222086 := by decide +kernel

def plan : Schedule 5503253131 5506806507 17158929882 17170574890 :=
  .leaf slice bounds.1

end Direct300.S1475
