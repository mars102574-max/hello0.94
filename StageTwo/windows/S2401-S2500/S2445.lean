import Direct300.Schedule

namespace Direct300.S2445

def slice : Slice := ⟨8907101387, 8910573589, 28454589029, 28466234037, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217013 := by decide +kernel

def plan : Schedule 8907101387 8910573589 28454589029 28466234037 :=
  .leaf slice bounds.1

end Direct300.S2445
