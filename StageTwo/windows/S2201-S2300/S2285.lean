import Direct300.Schedule

namespace Direct300.S2285

def slice : Slice := ⟨8350701423, 8354184284, 26591387520, 26603032529, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217679 := by decide +kernel

def plan : Schedule 8350701423 8354184284 26591387520 26603032529 :=
  .leaf slice bounds.1

end Direct300.S2285
