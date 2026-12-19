import Direct300.Schedule

namespace Direct300.S6066

def slice : Slice := ⟨21190862463, 21194197208, 70619371431, 70631015380, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208422 := by decide +kernel

def plan : Schedule 21190862463 21194197208 70619371431 70631015380 :=
  .leaf slice bounds.1

end Direct300.S6066
