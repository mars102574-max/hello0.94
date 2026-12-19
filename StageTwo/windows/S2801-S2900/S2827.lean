import Direct300.Schedule

namespace Direct300.S2827

def slice : Slice := ⟨10229054223, 10232503776, 32902982630, 32914627638, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215598 := by decide +kernel

def plan : Schedule 10229054223 10232503776 32902982630 32914627638 :=
  .leaf slice bounds.1

end Direct300.S2827
