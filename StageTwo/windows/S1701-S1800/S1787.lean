import Direct300.Schedule

namespace Direct300.S1787

def slice : Slice := ⟨6606876684, 6610398807, 20792172823, 20803817834, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220133 := by decide +kernel

def plan : Schedule 6606876684 6610398807 20792172823 20803817834 :=
  .leaf slice bounds.1

end Direct300.S1787
