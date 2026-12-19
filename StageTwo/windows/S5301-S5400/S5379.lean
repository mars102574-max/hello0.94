import Direct300.Schedule

namespace Direct300.S5379

def slice : Slice := ⟨18893993821, 18897346094, 62619978189, 62631622137, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209518 := by decide +kernel

def plan : Schedule 18893993821 18897346094 62619978189 62631622137 :=
  .leaf slice bounds.1

end Direct300.S5379
