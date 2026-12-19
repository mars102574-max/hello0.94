import Direct300.Schedule

namespace Direct300.S8110

def slice : Slice := ⟨27962337570, 27965630696, 94419604015, 94431247965, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205821 := by decide +kernel

def plan : Schedule 27962337570 27965630696 94419604015 94431247965 :=
  .leaf slice bounds.1

end Direct300.S8110
