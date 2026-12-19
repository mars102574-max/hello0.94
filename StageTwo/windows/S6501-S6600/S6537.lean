import Direct300.Schedule

namespace Direct300.S6537

def slice : Slice := ⟨22758951307, 22762275237, 76103671599, 76115315549, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207746 := by decide +kernel

def plan : Schedule 22758951307 22762275237 76103671599 76115315549 :=
  .leaf slice bounds.1

end Direct300.S6537
