import Direct300.Schedule

namespace Direct300.S3974

def slice : Slice := ⟨14154050833, 14157448373, 46259808444, 46271453453, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212347 := by decide +kernel

def plan : Schedule 14154050833 14157448373 46259808444 46271453453 :=
  .leaf slice bounds.1

end Direct300.S3974
