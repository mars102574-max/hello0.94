import Direct300.Schedule

namespace Direct300.S8294

def slice : Slice := ⟨28567981209, 28571271162, 96562090707, 96573734657, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205623 := by decide +kernel

def plan : Schedule 28567981209 28571271162 96562090707 96573734657 :=
  .leaf slice bounds.1

end Direct300.S8294
