import Direct300.Schedule

namespace Direct300.S3578

def slice : Slice := ⟨12805535066, 12808948474, 41648384709, 41660029721, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213338 := by decide +kernel

def plan : Schedule 12805535066 12808948474 41648384709 41660029721 :=
  .leaf slice bounds.1

end Direct300.S3578
