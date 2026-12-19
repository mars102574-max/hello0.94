import Direct300.Schedule

namespace Direct300.S6880

def slice : Slice := ⟨23897789538, 23901106111, 80097546247, 80109190196, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207286 := by decide +kernel

def plan : Schedule 23897789538 23901106111 80097546247 80109190196 :=
  .leaf slice bounds.1

end Direct300.S6880
