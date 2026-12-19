import Direct300.Schedule

namespace Direct300.S9072

def slice : Slice := ⟨31122581461, 31125858792, 105621083342, 105632727292, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204834 := by decide +kernel

def plan : Schedule 31122581461 31125858792 105621083342 105632727292 :=
  .leaf slice bounds.1

end Direct300.S9072
