import Direct300.Schedule

namespace Direct300.S3507

def slice : Slice := ⟨12563073865, 12566490318, 40821589042, 40833234049, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213529 := by decide +kernel

def plan : Schedule 12563073865 12566490318 40821589042 40833234049 :=
  .leaf slice bounds.1

end Direct300.S3507
