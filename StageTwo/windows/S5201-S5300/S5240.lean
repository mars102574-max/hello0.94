import Direct300.Schedule

namespace Direct300.S5240

def slice : Slice := ⟨18427760153, 18431116268, 61001469221, 61013113170, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209758 := by decide +kernel

def plan : Schedule 18427760153 18431116268 61001469221 61013113170 :=
  .leaf slice bounds.1

end Direct300.S5240
