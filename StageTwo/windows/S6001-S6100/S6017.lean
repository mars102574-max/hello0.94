import Direct300.Schedule

namespace Direct300.S6017

def slice : Slice := ⟨21027430580, 21030766502, 70048817909, 70060461858, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208496 := by decide +kernel

def plan : Schedule 21027430580 21030766502 70048817909 70060461858 :=
  .leaf slice bounds.1

end Direct300.S6017
