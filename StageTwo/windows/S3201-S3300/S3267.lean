import Direct300.Schedule

namespace Direct300.S3267

def slice : Slice := ⟨11741838187, 11745265458, 38026786776, 38038431787, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214205 := by decide +kernel

def plan : Schedule 11741838187 11745265458 38026786776 38038431787 :=
  .leaf slice bounds.1

end Direct300.S3267
