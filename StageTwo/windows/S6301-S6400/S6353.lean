import Direct300.Schedule

namespace Direct300.S6353

def slice : Slice := ⟨22146968975, 22150297026, 73961184909, 73972828858, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208004 := by decide +kernel

def plan : Schedule 22146968975 22150297026 73961184909 73972828858 :=
  .leaf slice bounds.1

end Direct300.S6353
