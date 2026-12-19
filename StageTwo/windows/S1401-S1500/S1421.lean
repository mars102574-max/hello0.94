import Direct300.Schedule

namespace Direct300.S1421

def slice : Slice := ⟨5311203132, 5314762646, 16530099374, 16541744381, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222470 := by decide +kernel

def plan : Schedule 5311203132 5314762646 16530099374 16541744381 :=
  .leaf slice bounds.1

end Direct300.S1421
