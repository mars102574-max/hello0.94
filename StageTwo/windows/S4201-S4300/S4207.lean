import Direct300.Schedule

namespace Direct300.S4207

def slice : Slice := ⟨14944675243, 14948064231, 48973095639, 48984740651, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211812 := by decide +kernel

def plan : Schedule 14944675243 14948064231 48973095639 48984740651 :=
  .leaf slice bounds.1

end Direct300.S4207
