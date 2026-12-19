import Direct300.Schedule

namespace Direct300.S6882

def slice : Slice := ⟨23904422663, 23907739194, 80120834146, 80132478094, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207284 := by decide +kernel

def plan : Schedule 23904422663 23907739194 80120834146 80132478094 :=
  .leaf slice bounds.1

end Direct300.S6882
