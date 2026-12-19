import Direct300.Schedule

namespace Direct300.S6088

def slice : Slice := ⟨21264221331, 21267555551, 70875538317, 70887182268, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208389 := by decide +kernel

def plan : Schedule 21264221331 21267555551 70875538317 70887182268 :=
  .leaf slice bounds.1

end Direct300.S6088
