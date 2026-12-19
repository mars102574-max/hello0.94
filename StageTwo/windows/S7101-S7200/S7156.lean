import Direct300.Schedule

namespace Direct300.S7156

def slice : Slice := ⟨24812383100, 24815694036, 83311276283, 83322920230, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206934 := by decide +kernel

def plan : Schedule 24812383100 24815694036 83311276283 83322920230 :=
  .leaf slice bounds.1

end Direct300.S7156
