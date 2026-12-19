import Direct300.Schedule

namespace Direct300.S2446

def slice : Slice := ⟨8910573589, 8914045727, 28466234037, 28477879045, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217009 := by decide +kernel

def plan : Schedule 8910573589 8914045727 28466234037 28477879045 :=
  .leaf slice bounds.1

end Direct300.S2446
