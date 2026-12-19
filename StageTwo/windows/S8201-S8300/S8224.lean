import Direct300.Schedule

namespace Direct300.S8224

def slice : Slice := ⟨28337642045, 28340933196, 95747014246, 95758658195, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205697 := by decide +kernel

def plan : Schedule 28337642045 28340933196 95747014246 95758658195 :=
  .leaf slice bounds.1

end Direct300.S8224
