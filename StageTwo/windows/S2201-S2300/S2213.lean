import Direct300.Schedule

namespace Direct300.S2213

def slice : Slice := ⟨8099751600, 8103239526, 25752946840, 25764591848, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217996 := by decide +kernel

def plan : Schedule 8099751600 8103239526 25752946840 25764591848 :=
  .leaf slice bounds.1

end Direct300.S2213
