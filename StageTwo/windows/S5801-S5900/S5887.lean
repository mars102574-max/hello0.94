import Direct300.Schedule

namespace Direct300.S5887

def slice : Slice := ⟨20593553631, 20596892728, 68535104484, 68546748436, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208694 := by decide +kernel

def plan : Schedule 20593553631 20596892728 68535104484 68546748436 :=
  .leaf slice bounds.1

end Direct300.S5887
