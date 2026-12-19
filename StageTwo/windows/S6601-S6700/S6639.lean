import Direct300.Schedule

namespace Direct300.S6639

def slice : Slice := ⟨23097879178, 23101200877, 77291354440, 77302998390, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207607 := by decide +kernel

def plan : Schedule 23097879178 23101200877 77291354440 77302998390 :=
  .leaf slice bounds.1

end Direct300.S6639
