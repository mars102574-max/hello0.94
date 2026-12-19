import Direct300.Schedule

namespace Direct300.S5197

def slice : Slice := ⟨18283420593, 18286777919, 60500779396, 60512423344, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209833 := by decide +kernel

def plan : Schedule 18283420593 18286777919 60500779396 60512423344 :=
  .leaf slice bounds.1

end Direct300.S5197
