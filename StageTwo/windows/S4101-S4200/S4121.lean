import Direct300.Schedule

namespace Direct300.S4121

def slice : Slice := ⟨14653088182, 14656480265, 47971624830, 47983269840, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212006 := by decide +kernel

def plan : Schedule 14653088182 14656480265 47971624830 47983269840 :=
  .leaf slice bounds.1

end Direct300.S4121
