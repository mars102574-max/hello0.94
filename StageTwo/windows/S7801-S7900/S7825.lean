import Direct300.Schedule

namespace Direct300.S7825

def slice : Slice := ⟨27023076066, 27026374264, 91101078433, 91112722383, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206138 := by decide +kernel

def plan : Schedule 27023076066 27026374264 91101078433 91112722383 :=
  .leaf slice bounds.1

end Direct300.S7825
