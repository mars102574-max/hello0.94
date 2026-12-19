import Direct300.Schedule

namespace Direct300.S3320

def slice : Slice := ⟨11923419350, 11926844160, 38643972276, 38655617288, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214051 := by decide +kernel

def plan : Schedule 11923419350 11926844160 38643972276 38655617288 :=
  .leaf slice bounds.1

end Direct300.S3320
