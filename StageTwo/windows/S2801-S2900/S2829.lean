import Direct300.Schedule

namespace Direct300.S2829

def slice : Slice := ⟨10235953275, 10239402719, 32926272648, 32937917658, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215591 := by decide +kernel

def plan : Schedule 10235953275 10239402719 32926272648 32937917658 :=
  .leaf slice bounds.1

end Direct300.S2829
