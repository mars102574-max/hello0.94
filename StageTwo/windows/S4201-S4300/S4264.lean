import Direct300.Schedule

namespace Direct300.S4264

def slice : Slice := ⟨15137790989, 15141177963, 49636861177, 49648506188, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211686 := by decide +kernel

def plan : Schedule 15137790989 15141177963 49636861177 49648506188 :=
  .leaf slice bounds.1

end Direct300.S4264
