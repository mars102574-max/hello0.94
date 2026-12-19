import Direct300.Schedule

namespace Direct300.S0644

def slice : Slice := ⟨2502585454, 2506276014, 7489098941, 7500730910, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230660 := by decide +kernel

def plan : Schedule 2502585454 2506276014 7489098941 7500730910 :=
  .leaf slice bounds.1

end Direct300.S0644
