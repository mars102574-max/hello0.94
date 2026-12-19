import Direct300.Schedule

namespace Direct300.S3064

def slice : Slice := ⟨11045109459, 11048546577, 35662849864, 35674494875, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214820 := by decide +kernel

def plan : Schedule 11045109459 11048546577 35662849864 35674494875 :=
  .leaf slice bounds.1

end Direct300.S3064
