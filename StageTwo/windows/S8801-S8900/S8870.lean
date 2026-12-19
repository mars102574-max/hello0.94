import Direct300.Schedule

namespace Direct300.S8870

def slice : Slice := ⟨30460241033, 30463521525, 103269005564, 103280649514, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205031 := by decide +kernel

def plan : Schedule 30460241033 30463521525 103269005564 103280649514 :=
  .leaf slice bounds.1

end Direct300.S8870
