import Direct300.Schedule

namespace Direct300.S2149

def slice : Slice := ⟨7876373833, 7879866414, 25007666236, 25019311246, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218287 := by decide +kernel

def plan : Schedule 7876373833 7879866414 25007666236 25019311246 :=
  .leaf slice bounds.1

end Direct300.S2149
