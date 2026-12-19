import Direct300.Schedule

namespace Direct300.S7334

def slice : Slice := ⟨25401417603, 25404725027, 85383899278, 85395543225, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206714 := by decide +kernel

def plan : Schedule 25401417603 25404725027 85383899278 85395543225 :=
  .leaf slice bounds.1

end Direct300.S7334
