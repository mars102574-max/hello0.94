import Direct300.Schedule

namespace Direct300.S1761

def slice : Slice := ⟨6515269607, 6518794098, 20489402578, 20501047589, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220281 := by decide +kernel

def plan : Schedule 6515269607 6518794098 20489402578 20501047589 :=
  .leaf slice bounds.1

end Direct300.S1761
