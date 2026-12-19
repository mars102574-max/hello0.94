import Direct300.Schedule

namespace Direct300.S0438

def slice : Slice := ⟨1735646719, 1739406693, 5092913201, 5104545169, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234999 := by decide +kernel

def plan : Schedule 1735646719 1739406693 5092913201 5104545169 :=
  .leaf slice bounds.1

end Direct300.S0438
