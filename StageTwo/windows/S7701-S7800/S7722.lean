import Direct300.Schedule

namespace Direct300.S7722

def slice : Slice := ⟨26683264018, 26686564099, 89901751644, 89913395596, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206256 := by decide +kernel

def plan : Schedule 26683264018 26686564099 89901751644 89913395596 :=
  .leaf slice bounds.1

end Direct300.S7722
