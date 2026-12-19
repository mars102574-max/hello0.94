import Direct300.Schedule

namespace Direct300.S1375

def slice : Slice := ⟨5147338530, 5150903478, 15994428939, 16006073949, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222810 := by decide +kernel

def plan : Schedule 5147338530 5150903478 15994428939 16006073949 :=
  .leaf slice bounds.1

end Direct300.S1375
