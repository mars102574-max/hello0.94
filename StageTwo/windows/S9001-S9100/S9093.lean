import Direct300.Schedule

namespace Direct300.S9093

def slice : Slice := ⟨31191402171, 31194679178, 105865606281, 105877250231, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204813 := by decide +kernel

def plan : Schedule 31191402171 31194679178 105865606281 105877250231 :=
  .leaf slice bounds.1

end Direct300.S9093
