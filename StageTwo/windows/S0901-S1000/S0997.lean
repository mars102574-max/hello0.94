import Direct300.Schedule

namespace Direct300.S0997

def slice : Slice := ⟨3790959569, 3794574371, 11595184218, 11606816187, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225926 := by decide +kernel

def plan : Schedule 3790959569 3794574371 11595184218 11606816187 :=
  .leaf slice bounds.1

end Direct300.S0997
