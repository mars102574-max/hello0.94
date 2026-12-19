import Direct300.Schedule

namespace Direct300.S5944

def slice : Slice := ⟨20783842813, 20787180508, 69198809602, 69210453552, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208606 := by decide +kernel

def plan : Schedule 20783842813 20787180508 69198809602 69210453552 :=
  .leaf slice bounds.1

end Direct300.S5944
