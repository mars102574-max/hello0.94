import Direct300.Schedule

namespace Direct300.S3042

def slice : Slice := ⟨10969480127, 10972918354, 35406659657, 35418304666, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214890 := by decide +kernel

def plan : Schedule 10969480127 10972918354 35406659657 35418304666 :=
  .leaf slice bounds.1

end Direct300.S3042
