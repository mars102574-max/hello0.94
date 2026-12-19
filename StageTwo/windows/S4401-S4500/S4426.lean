import Direct300.Schedule

namespace Direct300.S4426

def slice : Slice := ⟨15686012475, 15689393573, 51523294403, 51534938354, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211319 := by decide +kernel

def plan : Schedule 15686012475 15689393573 51523294403 51534938354 :=
  .leaf slice bounds.1

end Direct300.S4426
