import Direct300.Schedule

namespace Direct300.S5905

def slice : Slice := ⟨20653653585, 20656992238, 68744695573, 68756339527, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 208666 := by decide +kernel

def plan : Schedule 20653653585 20656992238 68744695573 68756339527 :=
  .leaf slice bounds.1

end Direct300.S5905
