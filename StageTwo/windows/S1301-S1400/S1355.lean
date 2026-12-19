import Direct300.Schedule

namespace Direct300.S1355

def slice : Slice := ⟨5076014184, 5079581556, 15761528749, 15773173758, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222961 := by decide +kernel

def plan : Schedule 5076014184 5079581556 15761528749 15773173758 :=
  .leaf slice bounds.1

end Direct300.S1355
