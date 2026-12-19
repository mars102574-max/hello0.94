import Direct300.Schedule

namespace Direct300.S7048

def slice : Slice := ⟨24454683651, 24457996764, 82053729747, 82065373695, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207070 := by decide +kernel

def plan : Schedule 24454683651 24457996764 82053729747 82065373695 :=
  .leaf slice bounds.1

end Direct300.S7048
