import Direct300.Schedule

namespace Direct300.S1269

def slice : Slice := ⟨4768752072, 4772330334, 14760057939, 14771702950, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223642 := by decide +kernel

def plan : Schedule 4768752072 4772330334 14760057939 14771702950 :=
  .leaf slice bounds.1

end Direct300.S1269
