import Direct300.Schedule

namespace Direct300.S0616

def slice : Slice := ⟨2399136438, 2402834876, 7163403792, 7175035762, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231153 := by decide +kernel

def plan : Schedule 2399136438 2402834876 7163403792 7175035762 :=
  .leaf slice bounds.1

end Direct300.S0616
