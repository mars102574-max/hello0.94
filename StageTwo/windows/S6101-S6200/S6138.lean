import Direct300.Schedule

namespace Direct300.S6138

def slice : Slice := ⟨21430903215, 21434236248, 71457735788, 71469379734, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208315 := by decide +kernel

def plan : Schedule 21430903215 21434236248 71457735788 71469379734 :=
  .leaf slice bounds.1

end Direct300.S6138
