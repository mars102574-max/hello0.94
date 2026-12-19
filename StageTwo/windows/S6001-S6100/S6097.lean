import Direct300.Schedule

namespace Direct300.S6097

def slice : Slice := ⟨21294228451, 21297562456, 70980333862, 70991977810, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208376 := by decide +kernel

def plan : Schedule 21294228451 21297562456 70980333862 70991977810 :=
  .leaf slice bounds.1

end Direct300.S6097
