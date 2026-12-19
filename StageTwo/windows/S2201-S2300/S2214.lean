import Direct300.Schedule

namespace Direct300.S2214

def slice : Slice := ⟨8103239526, 8106727381, 25764591848, 25776236860, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217991 := by decide +kernel

def plan : Schedule 8103239526 8106727381 25764591848 25776236860 :=
  .leaf slice bounds.1

end Direct300.S2214
