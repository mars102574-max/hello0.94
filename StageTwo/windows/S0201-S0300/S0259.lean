import Direct300.Schedule

namespace Direct300.S0259

def slice : Slice := ⟨1053223707, 1057092091, 3006744215, 3018404484, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 241774 := by decide +kernel

def plan : Schedule 1053223707 1057092091 3006744215 3018404484 :=
  .leaf slice bounds.1

end Direct300.S0259
