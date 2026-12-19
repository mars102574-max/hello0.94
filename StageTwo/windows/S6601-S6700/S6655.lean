import Direct300.Schedule

namespace Direct300.S6655

def slice : Slice := ⟨23151023763, 23154345115, 77477657630, 77489301577, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207585 := by decide +kernel

def plan : Schedule 23151023763 23154345115 77477657630 77489301577 :=
  .leaf slice bounds.1

end Direct300.S6655
