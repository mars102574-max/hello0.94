import Direct300.Schedule

namespace Direct300.S2488

def slice : Slice := ⟨9056348464, 9059817931, 28955324433, 28966969442, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216842 := by decide +kernel

def plan : Schedule 9056348464 9059817931 28955324433 28966969442 :=
  .leaf slice bounds.1

end Direct300.S2488
