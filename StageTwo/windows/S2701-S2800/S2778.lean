import Direct300.Schedule

namespace Direct300.S2778

def slice : Slice := ⟨10059958500, 10063410766, 32332377168, 32344022177, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215767 := by decide +kernel

def plan : Schedule 10059958500 10063410766 32332377168 32344022177 :=
  .leaf slice bounds.1

end Direct300.S2778
