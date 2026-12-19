import Direct300.Schedule

namespace Direct300.S8460

def slice : Slice := ⟨29113881723, 29117168878, 98494986308, 98506630257, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205448 := by decide +kernel

def plan : Schedule 29113881723 29117168878 98494986308 98506630257 :=
  .leaf slice bounds.1

end Direct300.S8460
