import Direct300.Schedule

namespace Direct300.S8461

def slice : Slice := ⟨29117168878, 29120456016, 98506630257, 98518274205, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205447 := by decide +kernel

def plan : Schedule 29117168878 29120456016 98506630257 98518274205 :=
  .leaf slice bounds.1

end Direct300.S8461
