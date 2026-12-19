import Direct300.Schedule

namespace Direct300.S2848

def slice : Slice := ⟨10301483360, 10304931767, 33147527827, 33159172838, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215526 := by decide +kernel

def plan : Schedule 10301483360 10304931767 33147527827 33159172838 :=
  .leaf slice bounds.1

end Direct300.S2848
