import Direct300.Schedule

namespace Direct300.S1356

def slice : Slice := ⟨5079581556, 5083148806, 15773173758, 15784818769, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222954 := by decide +kernel

def plan : Schedule 5079581556 5083148806 15773173758 15784818769 :=
  .leaf slice bounds.1

end Direct300.S1356
