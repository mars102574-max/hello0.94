import Direct300.Schedule

namespace Direct300.S4180

def slice : Slice := ⟨14853159100, 14856549052, 48658680386, 48670325396, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211872 := by decide +kernel

def plan : Schedule 14853159100 14856549052 48658680386 48670325396 :=
  .leaf slice bounds.1

end Direct300.S4180
