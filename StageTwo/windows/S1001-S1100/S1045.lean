import Direct300.Schedule

namespace Direct300.S1045

def slice : Slice := ⟨3964281112, 3967887942, 12153518761, 12165150728, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225427 := by decide +kernel

def plan : Schedule 3964281112 3967887942 12153518761 12165150728 :=
  .leaf slice bounds.1

end Direct300.S1045
