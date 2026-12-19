import Direct300.Schedule

namespace Direct300.S1552

def slice : Slice := ⟨5776543164, 5780088199, 18055595609, 18067240618, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221565 := by decide +kernel

def plan : Schedule 5776543164 5780088199 18055595609 18067240618 :=
  .leaf slice bounds.1

end Direct300.S1552
