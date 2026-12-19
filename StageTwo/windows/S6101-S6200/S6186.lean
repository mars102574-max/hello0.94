import Direct300.Schedule

namespace Direct300.S6186

def slice : Slice := ⟨21590862272, 21594194177, 72016645360, 72028289309, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208245 := by decide +kernel

def plan : Schedule 21590862272 21594194177 72016645360 72028289309 :=
  .leaf slice bounds.1

end Direct300.S6186
