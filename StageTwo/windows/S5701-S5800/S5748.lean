import Direct300.Schedule

namespace Direct300.S5748

def slice : Slice := ⟨20129176773, 20132519348, 66916595518, 66928239466, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208911 := by decide +kernel

def plan : Schedule 20129176773 20132519348 66916595518 66928239466 :=
  .leaf slice bounds.1

end Direct300.S5748
