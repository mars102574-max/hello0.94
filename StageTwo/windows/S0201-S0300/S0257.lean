import Direct300.Schedule

namespace Direct300.S0257

def slice : Slice := ⟨1045484687, 1049354574, 2983423685, 2995083951, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 241868 := by decide +kernel

def plan : Schedule 1045484687 1049354574 2983423685 2995083951 :=
  .leaf slice bounds.1

end Direct300.S0257
