import Direct300.Schedule

namespace Direct300.S5955

def slice : Slice := ⟨20820556115, 20823893541, 69326893046, 69338536993, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208590 := by decide +kernel

def plan : Schedule 20820556115 20823893541 69326893046 69338536993 :=
  .leaf slice bounds.1

end Direct300.S5955
