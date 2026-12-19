import Direct300.Schedule

namespace Direct300.S2244

def slice : Slice := ⟨8207844189, 8211329913, 26113942133, 26125587144, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217858 := by decide +kernel

def plan : Schedule 8207844189 8211329913 26113942133 26125587144 :=
  .leaf slice bounds.1

end Direct300.S2244
