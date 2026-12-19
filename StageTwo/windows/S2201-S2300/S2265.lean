import Direct300.Schedule

namespace Direct300.S2265

def slice : Slice := ⟨8281029630, 8284513881, 26358487329, 26370132340, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217766 := by decide +kernel

def plan : Schedule 8281029630 8284513881 26358487329 26370132340 :=
  .leaf slice bounds.1

end Direct300.S2265
