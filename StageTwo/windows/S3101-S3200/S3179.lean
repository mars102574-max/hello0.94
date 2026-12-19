import Direct300.Schedule

namespace Direct300.S3179

def slice : Slice := ⟨11440053059, 11443484514, 37002025947, 37013670956, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214466 := by decide +kernel

def plan : Schedule 11440053059 11443484514 37002025947 37013670956 :=
  .leaf slice bounds.1

end Direct300.S3179
