import Direct300.Schedule

namespace Direct300.S7447

def slice : Slice := ⟨25775034090, 25778339333, 86699665560, 86711309510, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206578 := by decide +kernel

def plan : Schedule 25775034090 25778339333 86699665560 86711309510 :=
  .leaf slice bounds.1

end Direct300.S7447
