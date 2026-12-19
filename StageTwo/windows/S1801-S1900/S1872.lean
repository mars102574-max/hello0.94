import Direct300.Schedule

namespace Direct300.S1872

def slice : Slice := ⟨6905939926, 6909454561, 21781998626, 21793643636, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219665 := by decide +kernel

def plan : Schedule 6905939926 6909454561 21781998626 21793643636 :=
  .leaf slice bounds.1

end Direct300.S1872
