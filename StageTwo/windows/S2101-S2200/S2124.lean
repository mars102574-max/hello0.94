import Direct300.Schedule

namespace Direct300.S2124

def slice : Slice := ⟨7789035180, 7792529621, 24716541001, 24728186012, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218403 := by decide +kernel

def plan : Schedule 7789035180 7792529621 24716541001 24728186012 :=
  .leaf slice bounds.1

end Direct300.S2124
