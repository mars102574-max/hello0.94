import Direct300.Schedule

namespace Direct300.S5497

def slice : Slice := ⟨19289375437, 19292724532, 63993964219, 64005608167, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209319 := by decide +kernel

def plan : Schedule 19289375437 19292724532 63993964219 64005608167 :=
  .leaf slice bounds.1

end Direct300.S5497
