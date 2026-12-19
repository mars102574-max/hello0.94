import Direct300.Schedule

namespace Direct300.S6215

def slice : Slice := ⟨21687478027, 21690809255, 72354319890, 72365963841, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208202 := by decide +kernel

def plan : Schedule 21687478027 21690809255 72354319890 72365963841 :=
  .leaf slice bounds.1

end Direct300.S6215
