import Direct300.Schedule

namespace Direct300.S0490

def slice : Slice := ⟨1930632763, 1934372276, 5697775622, 5709407590, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233720 := by decide +kernel

def plan : Schedule 1930632763 1934372276 5697775622 5709407590 :=
  .leaf slice bounds.1

end Direct300.S0490
