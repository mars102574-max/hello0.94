import Direct300.Schedule

namespace Direct300.S3506

def slice : Slice := ⟨12559657367, 12563073865, 40809944030, 40821589042, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213532 := by decide +kernel

def plan : Schedule 12559657367 12563073865 40809944030 40821589042 :=
  .leaf slice bounds.1

end Direct300.S3506
