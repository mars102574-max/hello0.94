import Direct300.Schedule

namespace Direct300.S4028

def slice : Slice := ⟨14337464062, 14340859572, 46888638953, 46900283962, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212220 := by decide +kernel

def plan : Schedule 14337464062 14340859572 46888638953 46900283962 :=
  .leaf slice bounds.1

end Direct300.S4028
