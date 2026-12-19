import Direct300.Schedule

namespace Direct300.S2837

def slice : Slice := ⟨10263547293, 10266996299, 33019432724, 33031077733, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215563 := by decide +kernel

def plan : Schedule 10263547293 10266996299 33019432724 33031077733 :=
  .leaf slice bounds.1

end Direct300.S2837
