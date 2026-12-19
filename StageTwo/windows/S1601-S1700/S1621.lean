import Direct300.Schedule

namespace Direct300.S1621

def slice : Slice := ⟨6020907240, 6024445175, 18859101258, 18870746267, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221121 := by decide +kernel

def plan : Schedule 6020907240 6024445175 18859101258 18870746267 :=
  .leaf slice bounds.1

end Direct300.S1621
