import Direct300.Schedule

namespace Direct300.S6640

def slice : Slice := ⟨23101200877, 23104522554, 77302998390, 77314642338, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207605 := by decide +kernel

def plan : Schedule 23101200877 23104522554 77302998390 77314642338 :=
  .leaf slice bounds.1

end Direct300.S6640
