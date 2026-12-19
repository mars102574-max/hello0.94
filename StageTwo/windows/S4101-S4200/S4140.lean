import Direct300.Schedule

namespace Direct300.S4140

def slice : Slice := ⟨14717531539, 14720922932, 48192880007, 48204525017, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211963 := by decide +kernel

def plan : Schedule 14717531539 14720922932 48192880007 48204525017 :=
  .leaf slice bounds.1

end Direct300.S4140
