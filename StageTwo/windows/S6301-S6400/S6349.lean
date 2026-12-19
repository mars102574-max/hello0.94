import Direct300.Schedule

namespace Direct300.S6349

def slice : Slice := ⟨22133656544, 22136984686, 73914609113, 73926253062, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208009 := by decide +kernel

def plan : Schedule 22133656544 22136984686 73914609113 73926253062 :=
  .leaf slice bounds.1

end Direct300.S6349
