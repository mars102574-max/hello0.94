import Direct300.Schedule

namespace Direct300.S2183

def slice : Slice := ⟨7995080362, 7998570452, 25403596558, 25415241568, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218131 := by decide +kernel

def plan : Schedule 7995080362 7998570452 25403596558 25415241568 :=
  .leaf slice bounds.1

end Direct300.S2183
