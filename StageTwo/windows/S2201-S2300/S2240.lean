import Direct300.Schedule

namespace Direct300.S2240

def slice : Slice := ⟨8193900588, 8197386594, 26067362095, 26079007104, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217876 := by decide +kernel

def plan : Schedule 8193900588 8197386594 26067362095 26079007104 :=
  .leaf slice bounds.1

end Direct300.S2240
