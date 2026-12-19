import Direct300.Schedule

namespace Direct300.S2589

def slice : Slice := ⟨9406450991, 9409914230, 30131470386, 30143115393, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216453 := by decide +kernel

def plan : Schedule 9406450991 9409914230 30131470386 30143115393 :=
  .leaf slice bounds.1

end Direct300.S2589
