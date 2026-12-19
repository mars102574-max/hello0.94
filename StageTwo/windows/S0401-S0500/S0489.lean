import Direct300.Schedule

namespace Direct300.S0489

def slice : Slice := ⟨1926892878, 1930632763, 5686143650, 5697775622, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 233743 := by decide +kernel

def plan : Schedule 1926892878 1930632763 5686143650 5697775622 :=
  .leaf slice bounds.1

end Direct300.S0489
