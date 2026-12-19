import Direct300.Schedule

namespace Direct300.S5241

def slice : Slice := ⟨18431116268, 18434472355, 61013113170, 61024757118, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209756 := by decide +kernel

def plan : Schedule 18431116268 18434472355 61013113170 61024757118 :=
  .leaf slice bounds.1

end Direct300.S5241
