import Direct300.Schedule

namespace Direct300.S9199

def slice : Slice := ⟨31538679444, 31541954827, 107099864916, 107111508868, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204712 := by decide +kernel

def plan : Schedule 31538679444 31541954827 107099864916 107111508868 :=
  .leaf slice bounds.1

end Direct300.S9199
