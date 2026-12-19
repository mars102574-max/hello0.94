import Direct300.Schedule

namespace Direct300.S6048

def slice : Slice := ⟨21130832961, 21134168137, 70409780339, 70421424288, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208449 := by decide +kernel

def plan : Schedule 21130832961 21134168137 70409780339 70421424288 :=
  .leaf slice bounds.1

end Direct300.S6048
