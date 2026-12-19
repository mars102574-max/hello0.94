import Direct300.Schedule

namespace Direct300.S2429

def slice : Slice := ⟨8851537392, 8855010625, 28268268878, 28279913885, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217078 := by decide +kernel

def plan : Schedule 8851537392 8855010625 28268268878 28279913885 :=
  .leaf slice bounds.1

end Direct300.S2429
