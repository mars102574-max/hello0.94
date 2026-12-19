import Direct300.Schedule

namespace Direct300.S0754

def slice : Slice := ⟨2906994436, 2910657310, 8768615600, 8780247571, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228930 := by decide +kernel

def plan : Schedule 2906994436 2910657310 8768615600 8780247571 :=
  .leaf slice bounds.1

end Direct300.S0754
