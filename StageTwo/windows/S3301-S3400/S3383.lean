import Direct300.Schedule

namespace Direct300.S3383

def slice : Slice := ⟨12139093030, 12142514968, 39377607873, 39389252880, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213872 := by decide +kernel

def plan : Schedule 12139093030 12142514968 39377607873 39389252880 :=
  .leaf slice bounds.1

end Direct300.S3383
