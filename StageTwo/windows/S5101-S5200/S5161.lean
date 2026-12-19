import Direct300.Schedule

namespace Direct300.S5161

def slice : Slice := ⟨18162537960, 18165896309, 60081597216, 60093241167, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209897 := by decide +kernel

def plan : Schedule 18162537960 18165896309 60081597216 60093241167 :=
  .leaf slice bounds.1

end Direct300.S5161
