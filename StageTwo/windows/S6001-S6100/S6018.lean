import Direct300.Schedule

namespace Direct300.S6018

def slice : Slice := ⟨21030766502, 21034102400, 70060461858, 70072105808, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208494 := by decide +kernel

def plan : Schedule 21030766502 21034102400 70060461858 70072105808 :=
  .leaf slice bounds.1

end Direct300.S6018
