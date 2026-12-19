import Direct300.Schedule

namespace Direct300.S8459

def slice : Slice := ⟨29110594551, 29113881723, 98483342356, 98494986308, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205449 := by decide +kernel

def plan : Schedule 29110594551 29113881723 98483342356 98494986308 :=
  .leaf slice bounds.1

end Direct300.S8459
