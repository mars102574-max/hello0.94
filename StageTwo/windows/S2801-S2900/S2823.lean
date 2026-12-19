import Direct300.Schedule

namespace Direct300.S2823

def slice : Slice := ⟨10215255460, 10218705233, 32856402591, 32868047600, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215611 := by decide +kernel

def plan : Schedule 10215255460 10218705233 32856402591 32868047600 :=
  .leaf slice bounds.1

end Direct300.S2823
