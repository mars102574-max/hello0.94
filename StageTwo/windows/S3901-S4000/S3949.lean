import Direct300.Schedule

namespace Direct300.S3949

def slice : Slice := ⟨14069100002, 14072498492, 45968683208, 45980328219, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212406 := by decide +kernel

def plan : Schedule 14069100002 14072498492 45968683208 45980328219 :=
  .leaf slice bounds.1

end Direct300.S3949
