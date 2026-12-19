import Direct300.Schedule

namespace Direct300.S8559

def slice : Slice := ⟨29439229516, 29442515030, 99647737299, 99659381247, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205345 := by decide +kernel

def plan : Schedule 29439229516 29442515030 99647737299 99659381247 :=
  .leaf slice bounds.1

end Direct300.S8559
