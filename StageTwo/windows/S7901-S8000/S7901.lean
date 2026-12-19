import Direct300.Schedule

namespace Direct300.S7901

def slice : Slice := ⟨27273687573, 27276984399, 91986018589, 91997662539, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206052 := by decide +kernel

def plan : Schedule 27273687573 27276984399 91986018589 91997662539 :=
  .leaf slice bounds.1

end Direct300.S7901
