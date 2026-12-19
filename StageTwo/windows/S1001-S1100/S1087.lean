import Direct300.Schedule

namespace Direct300.S1087

def slice : Slice := ⟨4115630606, 4119230783, 12642061483, 12653693453, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225012 := by decide +kernel

def plan : Schedule 4115630606 4119230783 12642061483 12653693453 :=
  .leaf slice bounds.1

end Direct300.S1087
