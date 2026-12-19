import Direct300.Schedule

namespace Direct300.S2294

def slice : Slice := ⟨8382044689, 8385526930, 26696192603, 26707837615, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217641 := by decide +kernel

def plan : Schedule 8382044689 8385526930 26696192603 26707837615 :=
  .leaf slice bounds.1

end Direct300.S2294
