import Direct300.Schedule

namespace Direct300.S1320

def slice : Slice := ⟨4951078435, 4954650145, 15353953421, 15365598429, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223232 := by decide +kernel

def plan : Schedule 4951078435 4954650145 15353953421 15365598429 :=
  .leaf slice bounds.1

end Direct300.S1320
