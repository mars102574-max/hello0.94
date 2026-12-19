import Direct300.Schedule

namespace Direct300.S4854

def slice : Slice := ⟨17130147456, 17133514849, 56506904751, 56518548700, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210463 := by decide +kernel

def plan : Schedule 17130147456 17133514849 56506904751 56518548700 :=
  .leaf slice bounds.1

end Direct300.S4854
