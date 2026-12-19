import Direct300.Schedule

namespace Direct300.S6187

def slice : Slice := ⟨21594194177, 21597526058, 72028289309, 72039933257, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208243 := by decide +kernel

def plan : Schedule 21594194177 21597526058 72028289309 72039933257 :=
  .leaf slice bounds.1

end Direct300.S6187
