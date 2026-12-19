import Direct300.Schedule

namespace Direct300.S6226

def slice : Slice := ⟨21724120252, 21727451224, 72482403335, 72494047285, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208186 := by decide +kernel

def plan : Schedule 21724120252 21727451224 72482403335 72494047285 :=
  .leaf slice bounds.1

end Direct300.S6226
