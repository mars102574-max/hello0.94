import Direct300.Schedule

namespace Direct300.S2363

def slice : Slice := ⟨8622159518, 8625637085, 27499698256, 27511343265, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217348 := by decide +kernel

def plan : Schedule 8622159518 8625637085 27499698256 27511343265 :=
  .leaf slice bounds.1

end Direct300.S2363
