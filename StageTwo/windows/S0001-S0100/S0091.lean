import Direct300.Schedule

namespace Direct300.S0091

def slice : Slice := ⟨387974320, 391985156, 1045923507, 1057377781, 11454274⟩

theorem bounds : slice.Valid ∧ slice.pages = 250678 := by decide +kernel

def plan : Schedule 387974320 391985156 1045923507 1057377781 :=
  .leaf slice bounds.1

end Direct300.S0091
