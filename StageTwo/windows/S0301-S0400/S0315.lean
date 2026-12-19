import Direct300.Schedule

namespace Direct300.S0315

def slice : Slice := ⟨1268781539, 1272612326, 3659719127, 3671379396, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 239425 := by decide +kernel

def plan : Schedule 1268781539 1272612326 3659719127 3671379396 :=
  .leaf slice bounds.1

end Direct300.S0315
