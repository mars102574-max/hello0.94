import Direct300.Schedule

namespace Direct300.S4060

def slice : Slice := ⟨14446101929, 14449496250, 47261279255, 47272924264, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212146 := by decide +kernel

def plan : Schedule 14446101929 14449496250 47261279255 47272924264 :=
  .leaf slice bounds.1

end Direct300.S4060
