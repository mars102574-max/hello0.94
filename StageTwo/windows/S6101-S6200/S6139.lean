import Direct300.Schedule

namespace Direct300.S6139

def slice : Slice := ⟨21434236248, 21437569259, 71469379734, 71481023687, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208314 := by decide +kernel

def plan : Schedule 21434236248 21437569259 71469379734 71481023687 :=
  .leaf slice bounds.1

end Direct300.S6139
