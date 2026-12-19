import Direct300.Schedule

namespace Direct300.S2382

def slice : Slice := ⟨8688221926, 8691698232, 27720953435, 27732598444, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217270 := by decide +kernel

def plan : Schedule 8688221926 8691698232 27720953435 27732598444 :=
  .leaf slice bounds.1

end Direct300.S2382
