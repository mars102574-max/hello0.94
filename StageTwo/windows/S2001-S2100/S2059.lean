import Direct300.Schedule

namespace Direct300.S2059

def slice : Slice := ⟨7561734141, 7565233530, 23959615389, 23971260398, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218712 := by decide +kernel

def plan : Schedule 7561734141 7565233530 23959615389 23971260398 :=
  .leaf slice bounds.1

end Direct300.S2059
