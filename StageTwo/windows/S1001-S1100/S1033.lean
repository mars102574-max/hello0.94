import Direct300.Schedule

namespace Direct300.S1033

def slice : Slice := ⟨3920986459, 3924595245, 12013935123, 12025567094, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225550 := by decide +kernel

def plan : Schedule 3920986459 3924595245 12013935123 12025567094 :=
  .leaf slice bounds.1

end Direct300.S1033
