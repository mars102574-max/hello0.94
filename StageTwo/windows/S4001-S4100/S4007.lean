import Direct300.Schedule

namespace Direct300.S4007

def slice : Slice := ⟨14266149714, 14269546010, 46644093755, 46655738764, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212269 := by decide +kernel

def plan : Schedule 14266149714 14269546010 46644093755 46655738764 :=
  .leaf slice bounds.1

end Direct300.S4007
