import Direct300.Schedule

namespace Direct300.S6188

def slice : Slice := ⟨21597526058, 21600857916, 72039933257, 72051577205, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208242 := by decide +kernel

def plan : Schedule 21597526058 21600857916 72039933257 72051577205 :=
  .leaf slice bounds.1

end Direct300.S6188
