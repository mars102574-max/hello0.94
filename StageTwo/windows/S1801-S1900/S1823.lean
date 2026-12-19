import Direct300.Schedule

namespace Direct300.S1823

def slice : Slice := ⟨6733616577, 6737135482, 21211393162, 21223038171, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219932 := by decide +kernel

def plan : Schedule 6733616577 6737135482 21211393162 21223038171 :=
  .leaf slice bounds.1

end Direct300.S1823
