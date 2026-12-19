import Direct300.Schedule

namespace Direct300.S2912

def slice : Slice := ⟨10522072594, 10525517561, 33892808431, 33904453440, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215311 := by decide +kernel

def plan : Schedule 10522072594 10525517561 33892808431 33904453440 :=
  .leaf slice bounds.1

end Direct300.S2912
