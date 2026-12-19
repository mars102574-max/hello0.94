import Direct300.Schedule

namespace Direct300.S5460

def slice : Slice := ⟨19165440146, 19168790229, 63563138092, 63574782037, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 209381 := by decide +kernel

def plan : Schedule 19165440146 19168790229 63563138092 63574782037 :=
  .leaf slice bounds.1

end Direct300.S5460
