import Direct300.Schedule

namespace Direct300.S5891

def slice : Slice := ⟨20606909868, 20610248865, 68581680284, 68593324233, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208688 := by decide +kernel

def plan : Schedule 20606909868 20610248865 68581680284 68593324233 :=
  .leaf slice bounds.1

end Direct300.S5891
