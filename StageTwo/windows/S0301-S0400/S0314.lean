import Direct300.Schedule

namespace Direct300.S0314

def slice : Slice := ⟨1264950148, 1268781539, 3648058862, 3659719127, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239462 := by decide +kernel

def plan : Schedule 1264950148 1268781539 3648058862 3659719127 :=
  .leaf slice bounds.1

end Direct300.S0314
