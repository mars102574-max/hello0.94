import Direct300.Schedule

namespace Direct300.S8433

def slice : Slice := ⟨29025122228, 29028409834, 98180599672, 98192243622, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205476 := by decide +kernel

def plan : Schedule 29025122228 29028409834 98180599672 98192243622 :=
  .leaf slice bounds.1

end Direct300.S8433
