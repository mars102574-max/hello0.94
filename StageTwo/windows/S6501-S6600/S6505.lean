import Direct300.Schedule

namespace Direct300.S6505

def slice : Slice := ⟨22652573888, 22655898526, 75731065216, 75742709168, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207790 := by decide +kernel

def plan : Schedule 22652573888 22655898526 75731065216 75742709168 :=
  .leaf slice bounds.1

end Direct300.S6505
