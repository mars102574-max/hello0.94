import Direct300.Schedule

namespace Direct300.S5157

def slice : Slice := ⟨18149104281, 18152462744, 60035021419, 60046665370, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209904 := by decide +kernel

def plan : Schedule 18149104281 18152462744 60035021419 60046665370 :=
  .leaf slice bounds.1

end Direct300.S5157
