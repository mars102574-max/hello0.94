import Direct300.Schedule

namespace Direct300.S4187

def slice : Slice := ⟨14876888009, 14880277710, 48740195450, 48751840460, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211857 := by decide +kernel

def plan : Schedule 14876888009 14880277710 48740195450 48751840460 :=
  .leaf slice bounds.1

end Direct300.S4187
