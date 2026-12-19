import Direct300.Schedule

namespace Direct300.S2838

def slice : Slice := ⟨10266996299, 10270445251, 33031077733, 33042722743, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215560 := by decide +kernel

def plan : Schedule 10266996299 10270445251 33031077733 33042722743 :=
  .leaf slice bounds.1

end Direct300.S2838
