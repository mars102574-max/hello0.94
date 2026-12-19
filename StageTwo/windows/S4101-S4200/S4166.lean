import Direct300.Schedule

namespace Direct300.S4166

def slice : Slice := ⟨14805696009, 14809086463, 48495650255, 48507295263, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211904 := by decide +kernel

def plan : Schedule 14805696009 14809086463 48495650255 48507295263 :=
  .leaf slice bounds.1

end Direct300.S4166
