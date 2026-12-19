import Direct300.Schedule

namespace Direct300.S3015

def slice : Slice := ⟨10876628790, 10880068391, 35092244401, 35103889411, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214976 := by decide +kernel

def plan : Schedule 10876628790 10880068391 35092244401 35103889411 :=
  .leaf slice bounds.1

end Direct300.S3015
