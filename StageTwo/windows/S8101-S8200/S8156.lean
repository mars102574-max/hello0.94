import Direct300.Schedule

namespace Direct300.S8156

def slice : Slice := ⟨28113803328, 28117095653, 94955225688, 94966869636, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205771 := by decide +kernel

def plan : Schedule 28113803328 28117095653 94955225688 94966869636 :=
  .leaf slice bounds.1

end Direct300.S8156
