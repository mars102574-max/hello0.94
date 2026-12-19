import Direct300.Schedule

namespace Direct300.S8775

def slice : Slice := ⟨30148521765, 30151803771, 102162830370, 102174474320, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205126 := by decide +kernel

def plan : Schedule 30148521765 30151803771 102162830370 102174474320 :=
  .leaf slice bounds.1

end Direct300.S8775
