import Direct300.Schedule

namespace Direct300.S1824

def slice : Slice := ⟨6737135482, 6740654299, 21223038171, 21234683182, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219927 := by decide +kernel

def plan : Schedule 6737135482 6740654299 21223038171 21234683182 :=
  .leaf slice bounds.1

end Direct300.S1824
