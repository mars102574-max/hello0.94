import Direct300.Schedule

namespace Direct300.S2245

def slice : Slice := ⟨8211329913, 8214815566, 26125587144, 26137232152, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217854 := by decide +kernel

def plan : Schedule 8211329913 8214815566 26125587144 26137232152 :=
  .leaf slice bounds.1

end Direct300.S2245
