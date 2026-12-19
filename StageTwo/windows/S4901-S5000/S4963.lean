import Direct300.Schedule

namespace Direct300.S4963

def slice : Slice := ⟨17497015464, 17500379576, 57776095237, 57787739184, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210257 := by decide +kernel

def plan : Schedule 17497015464 17500379576 57776095237 57787739184 :=
  .leaf slice bounds.1

end Direct300.S4963
