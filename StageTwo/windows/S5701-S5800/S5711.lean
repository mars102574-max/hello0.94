import Direct300.Schedule

namespace Direct300.S5711

def slice : Slice := ⟨20005483619, 20008827136, 66485769390, 66497413340, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208970 := by decide +kernel

def plan : Schedule 20005483619 20008827136 66485769390 66497413340 :=
  .leaf slice bounds.1

end Direct300.S5711
