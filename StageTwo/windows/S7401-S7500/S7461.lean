import Direct300.Schedule

namespace Direct300.S7461

def slice : Slice := ⟨25821305752, 25824610728, 86862680849, 86874324801, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206561 := by decide +kernel

def plan : Schedule 25821305752 25824610728 86862680849 86874324801 :=
  .leaf slice bounds.1

end Direct300.S7461
