import Direct300.Schedule

namespace Direct300.S5160

def slice : Slice := ⟨18159179583, 18162537960, 60069953268, 60081597216, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209899 := by decide +kernel

def plan : Schedule 18159179583 18162537960 60069953268 60081597216 :=
  .leaf slice bounds.1

end Direct300.S5160
