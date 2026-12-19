import Direct300.Schedule

namespace Direct300.S1909

def slice : Slice := ⟨7035924600, 7039436090, 22212863973, 22224508982, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219469 := by decide +kernel

def plan : Schedule 7035924600 7039436090 22212863973 22224508982 :=
  .leaf slice bounds.1

end Direct300.S1909
