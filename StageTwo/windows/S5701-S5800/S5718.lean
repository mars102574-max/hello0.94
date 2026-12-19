import Direct300.Schedule

namespace Direct300.S5718

def slice : Slice := ⟨20028887701, 20032231039, 66567277038, 66578920987, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208959 := by decide +kernel

def plan : Schedule 20028887701 20032231039 66567277038 66578920987 :=
  .leaf slice bounds.1

end Direct300.S5718
