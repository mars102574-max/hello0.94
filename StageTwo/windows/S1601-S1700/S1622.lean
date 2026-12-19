import Direct300.Schedule

namespace Direct300.S1622

def slice : Slice := ⟨6024445175, 6027983010, 18870746267, 18882391278, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221115 := by decide +kernel

def plan : Schedule 6024445175 6027983010 18870746267 18882391278 :=
  .leaf slice bounds.1

end Direct300.S1622
