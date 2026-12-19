import Direct300.Schedule

namespace Direct300.S1658

def slice : Slice := ⟨6151744447, 6155278709, 19289966606, 19301611615, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220892 := by decide +kernel

def plan : Schedule 6151744447 6155278709 19289966606 19301611615 :=
  .leaf slice bounds.1

end Direct300.S1658
