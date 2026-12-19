import Direct300.Schedule

namespace Direct300.S3181

def slice : Slice := ⟨11446915921, 11450347280, 37025315965, 37036960975, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214460 := by decide +kernel

def plan : Schedule 11446915921 11450347280 37025315965 37036960975 :=
  .leaf slice bounds.1

end Direct300.S3181
