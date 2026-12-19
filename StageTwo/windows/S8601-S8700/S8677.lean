import Direct300.Schedule

namespace Direct300.S8677

def slice : Slice := ⟨29826807133, 29830090719, 101021723327, 101033367277, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205225 := by decide +kernel

def plan : Schedule 29826807133 29830090719 101021723327 101033367277 :=
  .leaf slice bounds.1

end Direct300.S8677
