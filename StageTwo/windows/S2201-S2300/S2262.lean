import Direct300.Schedule

namespace Direct300.S2262

def slice : Slice := ⟨8270576460, 8274060920, 26323552304, 26335197313, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217779 := by decide +kernel

def plan : Schedule 8270576460 8274060920 26323552304 26335197313 :=
  .leaf slice bounds.1

end Direct300.S2262
