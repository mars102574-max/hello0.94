import Direct300.Schedule

namespace Direct300.S5461

def slice : Slice := ⟨19168790229, 19172140287, 63574782037, 63586425990, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209379 := by decide +kernel

def plan : Schedule 19168790229 19172140287 63574782037 63586425990 :=
  .leaf slice bounds.1

end Direct300.S5461
