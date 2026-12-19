import Direct300.Schedule

namespace Direct300.S2383

def slice : Slice := ⟨8691698232, 8695174472, 27732598444, 27744243453, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217265 := by decide +kernel

def plan : Schedule 8691698232 8695174472 27732598444 27744243453 :=
  .leaf slice bounds.1

end Direct300.S2383
