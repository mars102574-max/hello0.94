import Direct300.Schedule

namespace Direct300.S2277

def slice : Slice := ⟨8322836040, 8326319455, 26498227445, 26509872453, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217714 := by decide +kernel

def plan : Schedule 8322836040 8326319455 26498227445 26509872453 :=
  .leaf slice bounds.1

end Direct300.S2277
