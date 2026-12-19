import Direct300.Schedule

namespace Direct300.S1261

def slice : Slice := ⟨4740121242, 4743700557, 14666897864, 14678542873, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223708 := by decide +kernel

def plan : Schedule 4740121242 4743700557 14666897864 14678542873 :=
  .leaf slice bounds.1

end Direct300.S1261
