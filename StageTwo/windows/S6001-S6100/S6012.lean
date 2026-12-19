import Direct300.Schedule

namespace Direct300.S6012

def slice : Slice := ⟨21010750608, 21014086651, 69990598161, 70002242113, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208503 := by decide +kernel

def plan : Schedule 21010750608 21014086651 69990598161 70002242113 :=
  .leaf slice bounds.1

end Direct300.S6012
