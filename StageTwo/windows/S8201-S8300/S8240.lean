import Direct300.Schedule

namespace Direct300.S8240

def slice : Slice := ⟨28390298397, 28393589273, 95933317436, 95944961386, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205680 := by decide +kernel

def plan : Schedule 28390298397 28393589273 95933317436 95944961386 :=
  .leaf slice bounds.1

end Direct300.S8240
