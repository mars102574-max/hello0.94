import Direct300.Schedule

namespace Direct300.S2464

def slice : Slice := ⟨8973062282, 8976533269, 28675844208, 28687489216, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216937 := by decide +kernel

def plan : Schedule 8973062282 8976533269 28675844208 28687489216 :=
  .leaf slice bounds.1

end Direct300.S2464
