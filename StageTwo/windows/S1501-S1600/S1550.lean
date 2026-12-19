import Direct300.Schedule

namespace Direct300.S1550

def slice : Slice := ⟨5769452778, 5772998023, 18032305590, 18043950597, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221578 := by decide +kernel

def plan : Schedule 5769452778 5772998023 18032305590 18043950597 :=
  .leaf slice bounds.1

end Direct300.S1550
