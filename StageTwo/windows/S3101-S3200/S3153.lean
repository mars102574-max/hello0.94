import Direct300.Schedule

namespace Direct300.S3153

def slice : Slice := ⟨11350818230, 11354250945, 36699255704, 36710900711, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214545 := by decide +kernel

def plan : Schedule 11350818230 11354250945 36699255704 36710900711 :=
  .leaf slice bounds.1

end Direct300.S3153
