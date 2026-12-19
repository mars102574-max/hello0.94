import Direct300.Schedule

namespace Direct300.S6087

def slice : Slice := ⟨21260887087, 21264221331, 70863894366, 70875538317, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208391 := by decide +kernel

def plan : Schedule 21260887087 21264221331 70863894366 70875538317 :=
  .leaf slice bounds.1

end Direct300.S6087
