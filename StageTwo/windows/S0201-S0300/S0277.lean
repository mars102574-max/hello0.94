import Direct300.Schedule

namespace Direct300.S0277

def slice : Slice := ⟨1122742776, 1126598171, 3216629010, 3228289275, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 240963 := by decide +kernel

def plan : Schedule 1122742776 1126598171 3216629010 3228289275 :=
  .leaf slice bounds.1

end Direct300.S0277
