import Direct300.Schedule

namespace Direct300.S2351

def slice : Slice := ⟨8580423505, 8583901874, 27359958141, 27371603151, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217399 := by decide +kernel

def plan : Schedule 8580423505 8583901874 27359958141 27371603151 :=
  .leaf slice bounds.1

end Direct300.S2351
