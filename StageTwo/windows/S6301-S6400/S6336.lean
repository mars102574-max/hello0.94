import Direct300.Schedule

namespace Direct300.S6336

def slice : Slice := ⟨22090388625, 22093717063, 73763237769, 73774881718, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208028 := by decide +kernel

def plan : Schedule 22090388625 22093717063 73763237769 73774881718 :=
  .leaf slice bounds.1

end Direct300.S6336
