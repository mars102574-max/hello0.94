import Direct300.Schedule

namespace Direct300.S6156

def slice : Slice := ⟨21490894213, 21494226822, 71667326877, 71678970826, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208289 := by decide +kernel

def plan : Schedule 21490894213 21494226822 71667326877 71678970826 :=
  .leaf slice bounds.1

end Direct300.S6156
