import Direct300.Schedule

namespace Direct300.S2298

def slice : Slice := ⟨8395973239, 8399455204, 26742772643, 26754417651, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217623 := by decide +kernel

def plan : Schedule 8395973239 8399455204 26742772643 26754417651 :=
  .leaf slice bounds.1

end Direct300.S2298
