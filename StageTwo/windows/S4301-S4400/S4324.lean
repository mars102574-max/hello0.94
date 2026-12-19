import Direct300.Schedule

namespace Direct300.S4324

def slice : Slice := ⟨15340947618, 15344332503, 50335561743, 50347206754, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211556 := by decide +kernel

def plan : Schedule 15340947618 15344332503 50335561743 50347206754 :=
  .leaf slice bounds.1

end Direct300.S4324
