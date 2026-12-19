import Direct300.Schedule

namespace Direct300.S3627

def slice : Slice := ⟨12972742363, 12976153706, 42218990172, 42230635181, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213209 := by decide +kernel

def plan : Schedule 12972742363 12976153706 42218990172 42230635181 :=
  .leaf slice bounds.1

end Direct300.S3627
