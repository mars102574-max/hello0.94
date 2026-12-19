import Direct300.Schedule

namespace Direct300.S6538

def slice : Slice := ⟨22762275237, 22765599145, 76115315549, 76126959498, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207745 := by decide +kernel

def plan : Schedule 22762275237 22765599145 76115315549 76126959498 :=
  .leaf slice bounds.1

end Direct300.S6538
