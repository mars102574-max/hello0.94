import Direct300.Schedule

namespace Direct300.S5904

def slice : Slice := ⟨20650314909, 20653653585, 68733051627, 68744695573, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208668 := by decide +kernel

def plan : Schedule 20650314909 20653653585 68733051627 68744695573 :=
  .leaf slice bounds.1

end Direct300.S5904
