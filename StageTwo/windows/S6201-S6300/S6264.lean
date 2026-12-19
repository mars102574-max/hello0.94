import Direct300.Schedule

namespace Direct300.S6264

def slice : Slice := ⟨21850680867, 21854010958, 72924873412, 72936517362, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208131 := by decide +kernel

def plan : Schedule 21850680867 21854010958 72924873412 72936517362 :=
  .leaf slice bounds.1

end Direct300.S6264
