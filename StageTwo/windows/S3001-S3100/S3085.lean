import Direct300.Schedule

namespace Direct300.S3085

def slice : Slice := ⟨11117278405, 11120714472, 35907395061, 35919040073, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214755 := by decide +kernel

def plan : Schedule 11117278405 11120714472 35907395061 35919040073 :=
  .leaf slice bounds.1

end Direct300.S3085
