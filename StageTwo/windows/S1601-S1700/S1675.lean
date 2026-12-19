import Direct300.Schedule

namespace Direct300.S1675

def slice : Slice := ⟨6211813619, 6215346223, 19487931769, 19499576776, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220788 := by decide +kernel

def plan : Schedule 6211813619 6215346223 19487931769 19499576776 :=
  .leaf slice bounds.1

end Direct300.S1675
