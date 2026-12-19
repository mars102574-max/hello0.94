import Direct300.Schedule

namespace Direct300.S3266

def slice : Slice := ⟨11738410870, 11741838187, 38015141769, 38026786776, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214208 := by decide +kernel

def plan : Schedule 11738410870 11741838187 38015141769 38026786776 :=
  .leaf slice bounds.1

end Direct300.S3266
