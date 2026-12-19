import Direct300.Schedule

namespace Direct300.S2266

def slice : Slice := ⟨8284513881, 8287998062, 26370132340, 26381777349, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217762 := by decide +kernel

def plan : Schedule 8284513881 8287998062 26370132340 26381777349 :=
  .leaf slice bounds.1

end Direct300.S2266
