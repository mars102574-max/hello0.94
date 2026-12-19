import Direct300.Schedule

namespace Direct300.S6892

def slice : Slice := ⟨23937587037, 23940903359, 80237273640, 80248917587, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207271 := by decide +kernel

def plan : Schedule 23937587037 23940903359 80237273640 80248917587 :=
  .leaf slice bounds.1

end Direct300.S6892
