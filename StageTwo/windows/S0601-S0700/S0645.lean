import Direct300.Schedule

namespace Direct300.S0645

def slice : Slice := ⟨2506276014, 2509966300, 7500730910, 7512362881, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230643 := by decide +kernel

def plan : Schedule 2506276014 2509966300 7500730910 7512362881 :=
  .leaf slice bounds.1

end Direct300.S0645
