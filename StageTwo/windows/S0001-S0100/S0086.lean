import Direct300.Schedule

namespace Direct300.S0086

def slice : Slice := ⟨367884871, 371907561, 988652125, 1000106403, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 251419 := by decide +kernel

def plan : Schedule 367884871 371907561 988652125 1000106403 :=
  .leaf slice bounds.1

end Direct300.S0086
