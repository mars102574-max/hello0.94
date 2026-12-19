import Direct300.Schedule

namespace Direct300.S6247

def slice : Slice := ⟨21794065781, 21797396265, 72726926272, 72738570221, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208156 := by decide +kernel

def plan : Schedule 21794065781 21797396265 72726926272 72738570221 :=
  .leaf slice bounds.1

end Direct300.S6247
