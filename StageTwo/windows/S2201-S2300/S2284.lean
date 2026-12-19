import Direct300.Schedule

namespace Direct300.S2284

def slice : Slice := ⟨8347218492, 8350701423, 26579742510, 26591387520, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217684 := by decide +kernel

def plan : Schedule 8347218492 8350701423 26579742510 26591387520 :=
  .leaf slice bounds.1

end Direct300.S2284
