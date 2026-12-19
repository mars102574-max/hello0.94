import Direct300.Schedule

namespace Direct300.S2215

def slice : Slice := ⟨8106727381, 8110215164, 25776236860, 25787881869, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217987 := by decide +kernel

def plan : Schedule 8106727381 8110215164 25776236860 25787881869 :=
  .leaf slice bounds.1

end Direct300.S2215
