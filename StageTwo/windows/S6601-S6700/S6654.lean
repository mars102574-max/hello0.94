import Direct300.Schedule

namespace Direct300.S6654

def slice : Slice := ⟨23147702389, 23151023763, 77466013681, 77477657630, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207586 := by decide +kernel

def plan : Schedule 23147702389 23151023763 77466013681 77477657630 :=
  .leaf slice bounds.1

end Direct300.S6654
