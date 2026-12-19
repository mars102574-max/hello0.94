import Direct300.Schedule

namespace Direct300.S1876

def slice : Slice := ⟨6919997949, 6923512241, 21828578661, 21840223672, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219644 := by decide +kernel

def plan : Schedule 6919997949 6923512241 21828578661 21840223672 :=
  .leaf slice bounds.1

end Direct300.S1876
