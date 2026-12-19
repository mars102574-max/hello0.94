import Direct300.Schedule

namespace Direct300.S6532

def slice : Slice := ⟨22742331328, 22745655368, 76045451854, 76057095803, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207753 := by decide +kernel

def plan : Schedule 22742331328 22745655368 76045451854 76057095803 :=
  .leaf slice bounds.1

end Direct300.S6532
