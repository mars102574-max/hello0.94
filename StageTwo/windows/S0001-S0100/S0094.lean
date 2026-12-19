import Direct300.Schedule

namespace Direct300.S0094

def slice : Slice := ⟨400000000, 404179380, 1080286334, 1092242284, 11955950⟩

theorem bounds : slice.Valid ∧ slice.pages = 261212 := by decide +kernel

def plan : Schedule 400000000 404179380 1080286334 1092242284 :=
  .leaf slice bounds.1

end Direct300.S0094
