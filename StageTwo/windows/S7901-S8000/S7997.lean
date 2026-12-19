import Direct300.Schedule

namespace Direct300.S7997

def slice : Slice := ⟨27590101344, 27593396457, 93103837733, 93115481683, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205945 := by decide +kernel

def plan : Schedule 27590101344 27593396457 93103837733 93115481683 :=
  .leaf slice bounds.1

end Direct300.S7997
