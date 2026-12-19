import Direct300.Schedule

namespace Direct300.S6881

def slice : Slice := ⟨23901106111, 23904422663, 80109190196, 80120834146, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207285 := by decide +kernel

def plan : Schedule 23901106111 23904422663 80109190196 80120834146 :=
  .leaf slice bounds.1

end Direct300.S6881
