import Direct300.Schedule

namespace Direct300.S7135

def slice : Slice := ⟨24742848814, 24746160171, 83066753344, 83078397294, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206960 := by decide +kernel

def plan : Schedule 24742848814 24746160171 83066753344 83078397294 :=
  .leaf slice bounds.1

end Direct300.S7135
