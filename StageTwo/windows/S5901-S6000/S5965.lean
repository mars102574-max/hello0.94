import Direct300.Schedule

namespace Direct300.S5965

def slice : Slice := ⟨20853929282, 20857266464, 69443332540, 69454976489, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208574 := by decide +kernel

def plan : Schedule 20853929282 20857266464 69443332540 69454976489 :=
  .leaf slice bounds.1

end Direct300.S5965
