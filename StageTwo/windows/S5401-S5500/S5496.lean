import Direct300.Schedule

namespace Direct300.S5496

def slice : Slice := ⟨19286026315, 19289375437, 63982320269, 63993964219, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209321 := by decide +kernel

def plan : Schedule 19286026315 19289375437 63982320269 63993964219 :=
  .leaf slice bounds.1

end Direct300.S5496
