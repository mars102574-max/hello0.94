import Direct300.Schedule

namespace Direct300.S5956

def slice : Slice := ⟨20823893541, 20827230943, 69338536993, 69350180943, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208588 := by decide +kernel

def plan : Schedule 20823893541 20827230943 69338536993 69350180943 :=
  .leaf slice bounds.1

end Direct300.S5956
