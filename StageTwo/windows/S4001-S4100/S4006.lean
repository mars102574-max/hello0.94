import Direct300.Schedule

namespace Direct300.S4006

def slice : Slice := ⟨14262753381, 14266149714, 46632448747, 46644093755, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212271 := by decide +kernel

def plan : Schedule 14262753381 14266149714 46632448747 46644093755 :=
  .leaf slice bounds.1

end Direct300.S4006
