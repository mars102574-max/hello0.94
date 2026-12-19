import Direct300.Schedule

namespace Direct300.S3973

def slice : Slice := ⟨14150653255, 14154050833, 46248163433, 46259808444, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212349 := by decide +kernel

def plan : Schedule 14150653255 14154050833 46248163433 46259808444 :=
  .leaf slice bounds.1

end Direct300.S3973
