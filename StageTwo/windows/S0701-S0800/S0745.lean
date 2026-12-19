import Direct300.Schedule

namespace Direct300.S0745

def slice : Slice := ⟨2874018125, 2877683092, 8663927875, 8675559842, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 229061 := by decide +kernel

def plan : Schedule 2874018125 2877683092 8663927875 8675559842 :=
  .leaf slice bounds.1

end Direct300.S0745
