import Direct300.Schedule

namespace Direct300.S4870

def slice : Slice := ⟨17184022100, 17187389007, 56693207941, 56704851891, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210432 := by decide +kernel

def plan : Schedule 17184022100 17187389007 56693207941 56704851891 :=
  .leaf slice bounds.1

end Direct300.S4870
