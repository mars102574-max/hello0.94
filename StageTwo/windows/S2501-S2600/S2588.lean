import Direct300.Schedule

namespace Direct300.S2588

def slice : Slice := ⟨9402987691, 9406450991, 30119825376, 30131470386, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216457 := by decide +kernel

def plan : Schedule 9402987691 9406450991 30119825376 30131470386 :=
  .leaf slice bounds.1

end Direct300.S2588
