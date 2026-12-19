import Direct300.Schedule

namespace Direct300.S1751

def slice : Slice := ⟨6480019638, 6483545050, 20372952485, 20384597495, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220339 := by decide +kernel

def plan : Schedule 6480019638 6483545050 20372952485 20384597495 :=
  .leaf slice bounds.1

end Direct300.S1751
