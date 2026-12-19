import Direct300.Schedule

namespace Direct300.S8736

def slice : Slice := ⟨30020511017, 30023793650, 101708716341, 101720360293, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205165 := by decide +kernel

def plan : Schedule 30020511017 30023793650 101708716341 101720360293 :=
  .leaf slice bounds.1

end Direct300.S8736
