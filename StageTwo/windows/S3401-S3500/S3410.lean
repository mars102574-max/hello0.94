import Direct300.Schedule

namespace Direct300.S3410

def slice : Slice := ⟨12231469578, 12234890304, 39692023126, 39703668136, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213796 := by decide +kernel

def plan : Schedule 12231469578 12234890304 39692023126 39703668136 :=
  .leaf slice bounds.1

end Direct300.S3410
