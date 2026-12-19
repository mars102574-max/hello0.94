import Direct300.Schedule

namespace Direct300.S2428

def slice : Slice := ⟨8848064093, 8851537392, 28256623867, 28268268878, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217082 := by decide +kernel

def plan : Schedule 8848064093 8851537392 28256623867 28268268878 :=
  .leaf slice bounds.1

end Direct300.S2428
