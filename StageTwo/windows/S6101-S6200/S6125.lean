import Direct300.Schedule

namespace Direct300.S6125

def slice : Slice := ⟨21387571626, 21390904967, 71306364446, 71318008395, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208334 := by decide +kernel

def plan : Schedule 21387571626 21390904967 71306364446 71318008395 :=
  .leaf slice bounds.1

end Direct300.S6125
