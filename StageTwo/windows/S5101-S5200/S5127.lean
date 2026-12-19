import Direct300.Schedule

namespace Direct300.S5127

def slice : Slice := ⟨18048337112, 18051696433, 59685702936, 59697346886, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209958 := by decide +kernel

def plan : Schedule 18048337112 18051696433 59685702936 59697346886 :=
  .leaf slice bounds.1

end Direct300.S5127
