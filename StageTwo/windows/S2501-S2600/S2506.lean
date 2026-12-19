import Direct300.Schedule

namespace Direct300.S2506

def slice : Slice := ⟨9118789255, 9122257592, 29164934603, 29176579611, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216772 := by decide +kernel

def plan : Schedule 9118789255 9122257592 29164934603 29176579611 :=
  .leaf slice bounds.1

end Direct300.S2506
