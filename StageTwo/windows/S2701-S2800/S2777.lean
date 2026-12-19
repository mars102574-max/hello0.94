import Direct300.Schedule

namespace Direct300.S2777

def slice : Slice := ⟨10056506178, 10059958500, 32320732157, 32332377168, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215771 := by decide +kernel

def plan : Schedule 10056506178 10059958500 32320732157 32332377168 :=
  .leaf slice bounds.1

end Direct300.S2777
