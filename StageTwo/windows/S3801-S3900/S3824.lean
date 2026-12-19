import Direct300.Schedule

namespace Direct300.S3824

def slice : Slice := ⟨13643985030, 13647388369, 44513057030, 44524702039, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212709 := by decide +kernel

def plan : Schedule 13643985030 13647388369 44513057030 44524702039 :=
  .leaf slice bounds.1

end Direct300.S3824
