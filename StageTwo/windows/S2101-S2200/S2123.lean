import Direct300.Schedule

namespace Direct300.S2123

def slice : Slice := ⟨7785540664, 7789035180, 24704895990, 24716541001, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218408 := by decide +kernel

def plan : Schedule 7785540664 7789035180 24704895990 24716541001 :=
  .leaf slice bounds.1

end Direct300.S2123
