import Direct300.Schedule

namespace Direct300.S3214

def slice : Slice := ⟨11560125389, 11563555166, 37409601276, 37421246289, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 214362 := by decide +kernel

def plan : Schedule 11560125389 11563555166 37409601276 37421246289 :=
  .leaf slice bounds.1

end Direct300.S3214
