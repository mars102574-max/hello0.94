import Direct300.Schedule

namespace Direct300.S2048

def slice : Slice := ⟨7523235738, 7526735982, 23831520284, 23843165295, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218766 := by decide +kernel

def plan : Schedule 7523235738 7526735982 23831520284 23843165295 :=
  .leaf slice bounds.1

end Direct300.S2048
