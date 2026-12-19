import Direct300.Schedule

namespace Direct300.S2580

def slice : Slice := ⟨9375279116, 9378742900, 30026665299, 30038310310, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216487 := by decide +kernel

def plan : Schedule 9375279116 9378742900 30026665299 30038310310 :=
  .leaf slice bounds.1

end Direct300.S2580
