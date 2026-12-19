import Direct300.Schedule

namespace Direct300.S7347

def slice : Slice := ⟨25444412607, 25447719779, 85535270618, 85546914568, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206699 := by decide +kernel

def plan : Schedule 25444412607 25447719779 85535270618 85546914568 :=
  .leaf slice bounds.1

end Direct300.S7347
