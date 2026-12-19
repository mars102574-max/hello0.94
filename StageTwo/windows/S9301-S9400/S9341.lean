import Direct300.Schedule

namespace Direct300.S9341

def slice : Slice := ⟨32003632163, 32006905401, 108753305732, 108764949681, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204578 := by decide +kernel

def plan : Schedule 32003632163 32006905401 108753305732 108764949681 :=
  .leaf slice bounds.1

end Direct300.S9341
