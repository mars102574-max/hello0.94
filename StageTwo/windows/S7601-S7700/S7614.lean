import Direct300.Schedule

namespace Direct300.S7614

def slice : Slice := ⟨26326746417, 26330048501, 88644205109, 88655849059, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206381 := by decide +kernel

def plan : Schedule 26326746417 26330048501 88644205109 88655849059 :=
  .leaf slice bounds.1

end Direct300.S7614
