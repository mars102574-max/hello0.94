import Direct300.Schedule

namespace Direct300.S3016

def slice : Slice := ⟨10880068391, 10883507941, 35103889411, 35115534420, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214972 := by decide +kernel

def plan : Schedule 10880068391 10883507941 35103889411 35115534420 :=
  .leaf slice bounds.1

end Direct300.S3016
