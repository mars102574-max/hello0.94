import Direct300.Schedule

namespace Direct300.S5604

def slice : Slice := ⟨19647578762, 19650925040, 65239866803, 65251510755, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209143 := by decide +kernel

def plan : Schedule 19647578762 19650925040 65239866803 65251510755 :=
  .leaf slice bounds.1

end Direct300.S5604
