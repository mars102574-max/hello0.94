import Direct300.Schedule

namespace Direct300.S7157

def slice : Slice := ⟨24815694036, 24819004952, 83322920230, 83334564179, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206933 := by decide +kernel

def plan : Schedule 24815694036 24819004952 83322920230 83334564179 :=
  .leaf slice bounds.1

end Direct300.S7157
