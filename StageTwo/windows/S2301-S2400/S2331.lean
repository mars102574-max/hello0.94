import Direct300.Schedule

namespace Direct300.S2331

def slice : Slice := ⟨8510842006, 8514321721, 27127057954, 27138702961, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217483 := by decide +kernel

def plan : Schedule 8510842006 8514321721 27127057954 27138702961 :=
  .leaf slice bounds.1

end Direct300.S2331
