import Direct300.Schedule

namespace Direct300.S1855

def slice : Slice := ⟨6846177950, 6849694052, 21584033466, 21595678475, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219757 := by decide +kernel

def plan : Schedule 6846177950 6849694052 21584033466 21595678475 :=
  .leaf slice bounds.1

end Direct300.S1855
