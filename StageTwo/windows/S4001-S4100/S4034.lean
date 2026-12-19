import Direct300.Schedule

namespace Direct300.S4034

def slice : Slice := ⟨14357836563, 14361231849, 46958509009, 46970154018, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212206 := by decide +kernel

def plan : Schedule 14357836563 14361231849 46958509009 46970154018 :=
  .leaf slice bounds.1

end Direct300.S4034
