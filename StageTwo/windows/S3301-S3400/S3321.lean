import Direct300.Schedule

namespace Direct300.S3321

def slice : Slice := ⟨11926844160, 11930268923, 38655617288, 38667262296, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214048 := by decide +kernel

def plan : Schedule 11926844160 11930268923 38655617288 38667262296 :=
  .leaf slice bounds.1

end Direct300.S3321
