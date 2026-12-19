import Direct300.Schedule

namespace Direct300.S0144

def slice : Slice := ⟨602479771, 606461375, 1666401229, 1678049745, 11648516⟩

theorem bounds : slice.Valid ∧ slice.pages = 248851 := by decide +kernel

def plan : Schedule 602479771 606461375 1666401229 1678049745 :=
  .leaf slice bounds.1

end Direct300.S0144
