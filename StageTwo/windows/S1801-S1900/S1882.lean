import Direct300.Schedule

namespace Direct300.S1882

def slice : Slice := ⟨6941082414, 6944596192, 21898448719, 21910093728, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219612 := by decide +kernel

def plan : Schedule 6941082414 6944596192 21898448719 21910093728 :=
  .leaf slice bounds.1

end Direct300.S1882
