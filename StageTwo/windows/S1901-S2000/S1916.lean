import Direct300.Schedule

namespace Direct300.S1916

def slice : Slice := ⟨7060503267, 7064014170, 22294379039, 22306024049, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219432 := by decide +kernel

def plan : Schedule 7060503267 7064014170 22294379039 22306024049 :=
  .leaf slice bounds.1

end Direct300.S1916
