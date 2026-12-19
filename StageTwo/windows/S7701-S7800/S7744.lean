import Direct300.Schedule

namespace Direct300.S7744

def slice : Slice := ⟨26755861541, 26759161217, 90157918534, 90169562482, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206230 := by decide +kernel

def plan : Schedule 26755861541 26759161217 90157918534 90169562482 :=
  .leaf slice bounds.1

end Direct300.S7744
