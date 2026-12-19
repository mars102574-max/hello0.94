import Direct300.Schedule

namespace Direct300.S3579

def slice : Slice := ⟨12808948474, 12812361839, 41660029721, 41671674730, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213336 := by decide +kernel

def plan : Schedule 12808948474 12812361839 41660029721 41671674730 :=
  .leaf slice bounds.1

end Direct300.S3579
