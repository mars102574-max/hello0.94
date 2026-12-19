import Direct300.Schedule

namespace Direct300.S3905

def slice : Slice := ⟨13919528554, 13922928732, 45456302792, 45467947803, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212512 := by decide +kernel

def plan : Schedule 13919528554 13922928732 45456302792 45467947803 :=
  .leaf slice bounds.1

end Direct300.S3905
