import Direct300.Schedule

namespace Direct300.S5792

def slice : Slice := ⟨20276226164, 20279567628, 67428929293, 67440573243, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208842 := by decide +kernel

def plan : Schedule 20276226164 20279567628 67428929293 67440573243 :=
  .leaf slice bounds.1

end Direct300.S5792
