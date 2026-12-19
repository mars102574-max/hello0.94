import Direct300.Schedule

namespace Direct300.S8774

def slice : Slice := ⟨30145239743, 30148521765, 102151186420, 102162830370, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205127 := by decide +kernel

def plan : Schedule 30145239743 30148521765 102151186420 102162830370 :=
  .leaf slice bounds.1

end Direct300.S8774
