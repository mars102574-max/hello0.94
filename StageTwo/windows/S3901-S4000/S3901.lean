import Direct300.Schedule

namespace Direct300.S3901

def slice : Slice := ⟨13905927458, 13909327790, 45409722755, 45421367764, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212521 := by decide +kernel

def plan : Schedule 13905927458 13909327790 45409722755 45421367764 :=
  .leaf slice bounds.1

end Direct300.S3901
